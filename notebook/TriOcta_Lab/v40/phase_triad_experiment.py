"""
phase_triad_experiment.py

Experiment harness for Patch 3.9:
- scans (g, lambda) and logs:
  - plasticity lifetime T = max{t | v_rec(t) >= theta}  (Patch 3.8 definition)
  - triadic coherence |S(t)| and collective phase Phi(t)
  - slip events (Phi jumps of ~ 2π/3)
  - correlation markers with J_eff near zero and v_rec spikes

This file DOES NOT implement the core dynamics.
You must provide a ModelAdapter with:
  - reset(seed, params)
  - step() -> dict with at least:
      omega: complex[3]  (Ω1,Ω2,Ω3 at current step)
      v_rec: float       (recursive velocity)
      j_eff: float       (chirality diagnostic; Jeff = Im(Ω1 Ω2* Ω3) if you want)
      finite: bool       (True if all relevant values are finite)

Optional fields can be added; they will be carried into event logs if present.
"""

from __future__ import annotations

import csv
import math
from dataclasses import dataclass, asdict
from typing import Dict, Iterable, List, Optional, Tuple, Any

import numpy as np


# -------------------------
# Utilities: triad metrics
# -------------------------

def _wrap_angle_pi(a: float) -> float:
    """Wrap to (-pi, pi]."""
    return (a + math.pi) % (2 * math.pi) - math.pi


def omega_phases(omega: np.ndarray) -> np.ndarray:
    """Return phases φ_k from complex Ω_k."""
    return np.angle(omega)


def triad_S(phi: np.ndarray) -> complex:
    """S(t) = (1/3) Σ_k exp(i 3 φ_k)."""
    return (np.exp(1j * 3.0 * phi).sum()) / 3.0


def collective_phase(S: complex) -> float:
    """Φ = arg S."""
    return float(np.angle(S))


def coherence_mag(S: complex) -> float:
    """|S| in [0,1]."""
    return float(np.abs(S))


def detect_slip(phi_prev: float, phi_now: float, slip_tol: float = 0.25) -> Optional[int]:
    """
    Detect a triadic slip: ΔΦ ≈ ± 2π/3.
    Returns:
      +1 for +2π/3 slip, -1 for -2π/3 slip, None otherwise.
    """
    d = _wrap_angle_pi(phi_now - phi_prev)
    target = 2.0 * math.pi / 3.0
    if abs(d - target) <= slip_tol:
        return +1
    if abs(d + target) <= slip_tol:
        return -1
    return None


# --------------------------------
# Emission (optional, observational)
# --------------------------------

@dataclass
class EmissionGate:
    center: float          # θ_c for this channel
    half_width: float      # common gate half-width
    min_coherence: float   # |S| threshold

def in_gate(theta: float, center: float, half_width: float) -> bool:
    """Check if angle theta is within [center-half_width, center+half_width] on a circle."""
    d = _wrap_angle_pi(theta - center)
    return abs(d) <= half_width


# -------------------------
# Config + results
# -------------------------

@dataclass
class RunConfig:
    seed: int
    g: float
    eps: float
    k3: float
    dt: float
    steps: int

    lam: float = 0.0                 # λ in the 3.9 extension (phase coupling strength)
    theta_plastic: float = 0.8       # plasticity threshold (Patch 3.8)
    slip_tol: float = 0.25           # radians tolerance for ΔΦ ≈ ±2π/3
    jeff_zero: float = 1e-6          # "near-zero" Jeff marker for slip correlation
    vrec_spike: float = 1.2          # spike marker (tune after we see typical v_rec scale)

    enable_emission: bool = False
    emission_gates: Optional[List[EmissionGate]] = None


@dataclass
class RunSummary:
    seed: int
    g: float
    eps: float
    k3: float
    dt: float
    steps: int
    lam: float

    finite_last_step: int
    plasticity_T: int

    mean_coherence: float
    frac_high_coherence: float  # fraction of finite steps with |S| >= 0.9
    slip_count: int
    slip_plus: int
    slip_minus: int

    slips_near_jeff0: int
    slips_with_vrec_spike: int

    # emission (optional)
    detach_events: int
    regen_events: int


# -------------------------
# Adapter interface
# -------------------------

class ModelAdapter:
    """
    You will implement this wrapper around your actual model.

    Required:
      reset(seed, params_dict) -> None
      step() -> dict with keys:
        omega (np.ndarray shape (3,), dtype complex)
        v_rec (float)
        j_eff (float)
        finite (bool)
    """
    def reset(self, seed: int, params: Dict[str, Any]) -> None:
        raise NotImplementedError

    def step(self) -> Dict[str, Any]:
        raise NotImplementedError


# -------------------------
# Main runner
# -------------------------

def run_one(model: ModelAdapter, cfg: RunConfig,
            events_csv_path: str,
            summary_csv_path: str) -> RunSummary:
    """
    Runs one trajectory and appends:
      - event-level rows to events_csv_path
      - run-level summary row to summary_csv_path
    """

    # Reset model
    model.reset(cfg.seed, {
        "g": cfg.g,
        "eps": cfg.eps,
        "k3": cfg.k3,
        "dt": cfg.dt,
        "lam": cfg.lam,  # the model can ignore this if lam=0 baseline
    })

    # CSV setup (append mode)
    event_fields = [
        "seed", "g", "eps", "k3", "dt", "lam",
        "step", "finite", "v_rec", "j_eff",
        "coherence", "Phi",
        "slip", "slip_near_jeff0", "slip_with_vrec_spike",
        "event_type", "channel"
    ]

    # Trackers
    finite_last = -1
    plastic_T = -1

    coherence_vals: List[float] = []
    high_coh = 0

    slip_count = 0
    slip_plus = 0
    slip_minus = 0
    slips_near_jeff0 = 0
    slips_with_vrec_spike = 0

    detach_events = 0
    regen_events = 0

    phi_prev: Optional[float] = None
    detached = [False, False, False]  # for optional emission experiment

    def write_event_row(writer: csv.DictWriter, row: Dict[str, Any]) -> None:
        writer.writerow({k: row.get(k, "") for k in event_fields})

    with open(events_csv_path, "a", newline="") as f_ev:
        writer = csv.DictWriter(f_ev, fieldnames=event_fields)
        if f_ev.tell() == 0:
            writer.writeheader()

        for t in range(cfg.steps):
            out = model.step()

            omega = np.asarray(out["omega"], dtype=np.complex128)
            v_rec = float(out["v_rec"])
            j_eff = float(out["j_eff"])
            finite = bool(out["finite"])

            if finite:
                finite_last = t

            # Plasticity lifetime (Patch 3.8 definition)
            if finite and v_rec >= cfg.theta_plastic:
                plastic_T = t

            # Triad metrics
            if finite:
                phi = omega_phases(omega)
                S = triad_S(phi)
                coh = coherence_mag(S)
                Phi = collective_phase(S)

                coherence_vals.append(coh)
                if coh >= 0.9:
                    high_coh += 1
            else:
                coh = float("nan")
                Phi = float("nan")

            # Slip detection (uses Φ)
            slip = None
            slip_near_jeff0 = False
            slip_with_vrec_spike = False
            if finite and phi_prev is not None and not math.isnan(Phi) and not math.isnan(phi_prev):
                s = detect_slip(phi_prev, Phi, slip_tol=cfg.slip_tol)
                if s is not None:
                    slip = int(s)
                    slip_count += 1
                    if slip == +1:
                        slip_plus += 1
                    else:
                        slip_minus += 1

                    slip_near_jeff0 = abs(j_eff) <= cfg.jeff_zero
                    slip_with_vrec_spike = v_rec >= cfg.vrec_spike

                    if slip_near_jeff0:
                        slips_near_jeff0 += 1
                    if slip_with_vrec_spike:
                        slips_with_vrec_spike += 1

                    # log slip as an event
                    write_event_row(writer, {
                        "seed": cfg.seed, "g": cfg.g, "eps": cfg.eps, "k3": cfg.k3, "dt": cfg.dt, "lam": cfg.lam,
                        "step": t, "finite": finite, "v_rec": v_rec, "j_eff": j_eff,
                        "coherence": coh, "Phi": Phi,
                        "slip": slip, "slip_near_jeff0": slip_near_jeff0, "slip_with_vrec_spike": slip_with_vrec_spike,
                        "event_type": "slip", "channel": ""
                    })

            if finite:
                phi_prev = Phi

            # Optional: emission / regeneration (observational only)
            if cfg.enable_emission and finite and cfg.emission_gates is not None:
                # Use channel phases as θ_i
                theta = omega_phases(omega)
                # detachment rule: phase in gate AND coherence high enough
                for ch in range(3):
                    gate = cfg.emission_gates[ch]
                    if (not detached[ch]) and coh >= gate.min_coherence and in_gate(theta[ch], gate.center, gate.half_width):
                        detached[ch] = True
                        detach_events += 1
                        write_event_row(writer, {
                            "seed": cfg.seed, "g": cfg.g, "eps": cfg.eps, "k3": cfg.k3, "dt": cfg.dt, "lam": cfg.lam,
                            "step": t, "finite": finite, "v_rec": v_rec, "j_eff": j_eff,
                            "coherence": coh, "Phi": Phi,
                            "slip": "", "slip_near_jeff0": "", "slip_with_vrec_spike": "",
                            "event_type": "detach", "channel": ch
                        })

                # regeneration rule (placeholder):
                # - if detached and we revisit a "structural configuration"
                #   you can tighten this once we see your actual predicates in 3.9 code.
                for ch in range(3):
                    if detached[ch]:
                        # minimal safe predicate: high coherence + phase re-enters gate center vicinity
                        gate = cfg.emission_gates[ch]
                        if coh >= gate.min_coherence and in_gate(theta[ch], gate.center, gate.half_width * 0.5):
                            detached[ch] = False
                            regen_events += 1
                            write_event_row(writer, {
                                "seed": cfg.seed, "g": cfg.g, "eps": cfg.eps, "k3": cfg.k3, "dt": cfg.dt, "lam": cfg.lam,
                                "step": t, "finite": finite, "v_rec": v_rec, "j_eff": j_eff,
                                "coherence": coh, "Phi": Phi,
                                "slip": "", "slip_near_jeff0": "", "slip_with_vrec_spike": "",
                                "event_type": "regen", "channel": ch
                            })

            # Always write the per-step row (lightweight)
            write_event_row(writer, {
                "seed": cfg.seed, "g": cfg.g, "eps": cfg.eps, "k3": cfg.k3, "dt": cfg.dt, "lam": cfg.lam,
                "step": t, "finite": finite, "v_rec": v_rec, "j_eff": j_eff,
                "coherence": coh, "Phi": Phi,
                "slip": slip if slip is not None else "",
                "slip_near_jeff0": slip_near_jeff0 if slip is not None else "",
                "slip_with_vrec_spike": slip_with_vrec_spike if slip is not None else "",
                "event_type": "", "channel": ""
            })

            # Stop early if non-finite and you want speed (optional); for now keep going
            # so you can see how your model reports finiteness.

    # Summaries
    finite_steps = max(0, finite_last + 1)
    mean_coh = float(np.nanmean(coherence_vals)) if coherence_vals else float("nan")
    frac_high = (high_coh / finite_steps) if finite_steps > 0 else float("nan")

    summary = RunSummary(
        seed=cfg.seed, g=cfg.g, eps=cfg.eps, k3=cfg.k3, dt=cfg.dt, steps=cfg.steps, lam=cfg.lam,
        finite_last_step=finite_last,
        plasticity_T=plastic_T,
        mean_coherence=mean_coh,
        frac_high_coherence=frac_high,
        slip_count=slip_count,
        slip_plus=slip_plus,
        slip_minus=slip_minus,
        slips_near_jeff0=slips_near_jeff0,
        slips_with_vrec_spike=slips_with_vrec_spike,
        detach_events=detach_events,
        regen_events=regen_events,
    )

    # Append summary row
    summary_fields = list(asdict(summary).keys())
    with open(summary_csv_path, "a", newline="") as f_sum:
        w = csv.DictWriter(f_sum, fieldnames=summary_fields)
        if f_sum.tell() == 0:
            w.writeheader()
        w.writerow(asdict(summary))

    return summary


def run_grid(model: ModelAdapter,
             seeds: Iterable[int],
             gs: Iterable[float],
             lams: Iterable[float],
             eps: float,
             k3: float,
             dt: float,
             steps: int,
             out_prefix: str = "phase_triad") -> None:
    """
    Run a parameter grid and write:
      - {out_prefix}_events.csv
      - {out_prefix}_summary.csv
    """
    events_path = f"{out_prefix}_events.csv"
    summary_path = f"{out_prefix}_summary.csv"

    for seed in seeds:
        for g in gs:
            for lam in lams:
                cfg = RunConfig(
                    seed=seed, g=g, eps=eps, k3=k3, dt=dt, steps=steps,
                    lam=lam,
                )
                print(f"RUN seed={seed} g={g:.6f} lam={lam:.4f}")
                run_one(model, cfg, events_path, summary_path)


# -------------------------
# Example "main"
# -------------------------

if __name__ == "__main__":
    # You will replace DummyAdapter with your real adapter once you send the 3.9 python.
    class DummyAdapter(ModelAdapter):
        def reset(self, seed: int, params: Dict[str, Any]) -> None:
            self.rng = np.random.default_rng(seed)
            self.t = 0
            self.lam = float(params.get("lam", 0.0))

        def step(self) -> Dict[str, Any]:
            # Fake dynamics for smoke-testing the harness only.
            self.t += 1
            omega = np.exp(1j * self.rng.normal(size=3))
            v_rec = float(abs(self.rng.normal()) + 0.3)
            j_eff = float(self.rng.normal() * 1e-5)
            finite = True
            return {"omega": omega, "v_rec": v_rec, "j_eff": j_eff, "finite": finite}

    model = DummyAdapter()
    run_grid(
        model=model,
        seeds=[0, 1],
        gs=[0.664, 0.667, 0.668],
        lams=[0.0, 0.02, 0.05],
        eps=0.003,
        k3=1.0,
        dt=0.02,
        steps=2000,
        out_prefix="phase_triad_test",
    )
