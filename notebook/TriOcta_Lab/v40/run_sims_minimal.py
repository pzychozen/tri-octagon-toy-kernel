#!/usr/bin/env python3
"""
run_sims_minimal.py

Minimal simulation runner + diagnostics for the Patch 3.9.4 SIMS story:
- delayed-onset instability measured by finite_last_step (survival time)
- event-conditioned sampling via a GapGate-like trigger on Phi_coll vs six-ray scaffold
- optional coherence constraint (S_mag >= coh_min) at emission times

This is intentionally *not* the full unified diagnostics suite.

Outputs:
- summary_all.csv: one row per run (seed, params, finite_last_step, emit counts, first event times)

Dependencies:
- model_core.py (TriOctaPhaseLockModel, ModelParams, ModelState)
- phase_triad_sync.triad_coherence
- sims_diagnostics.py (paper-focused run-level recorder)
"""

from __future__ import annotations

import argparse
import csv
import math
import os
from dataclasses import asdict
from typing import Iterable, List, Tuple

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel  # noqa
from phase_triad_sync import triad_coherence  # noqa
from sims_diagnostics import SIMSDiagnostics  # noqa


def wrap_pi(x: float) -> float:
    """Wrap angle to [-pi, pi)."""
    y = (x + math.pi) % (2.0 * math.pi) - math.pi
    # Handle edge case where y == pi after modulo
    if y >= math.pi:
        y -= 2.0 * math.pi
    return y


def ray_distance(phi: float, n_rays: int = 6) -> float:
    """Min angular distance from phi to the nearest of n_rays equally spaced rays."""
    best = float("inf")
    for k in range(n_rays):
        theta_k = k * (2.0 * math.pi / n_rays)
        d = abs(wrap_pi(phi - theta_k))
        if d < best:
            best = d
    return best


def parse_int_list(xs: List[str]) -> List[int]:
    out: List[int] = []
    for x in xs:
        if "-" in x:
            a, b = x.split("-", 1)
            a_i, b_i = int(a), int(b)
            step = 1 if b_i >= a_i else -1
            out.extend(list(range(a_i, b_i + step, step)))
        else:
            out.append(int(x))
    return out


def parse_float_list(xs: List[str]) -> List[float]:
    return [float(x) for x in xs]


def init_state(seed: int) -> ModelState:
    rng = np.random.default_rng(seed)
    # small random complex amplitudes
    re = rng.normal(0.0, 0.05, size=3)
    im = rng.normal(0.0, 0.05, size=3)
    Omega0 = (re + 1j * im).astype(np.complex128)
    return ModelState(Omega=Omega0)


def is_finite_state(st: ModelState) -> bool:
    # conservative finiteness check across the primary state variables
    if not np.all(np.isfinite(st.Omega.real)) or not np.all(np.isfinite(st.Omega.imag)):
        return False
    if not np.isfinite(st.z) or not np.all(np.isfinite(st.Z_vec)):
        return False
    if not np.all(np.isfinite(st.Z_macro)) or not np.all(np.isfinite(st.Z_chiral)):
        return False
    if not np.isfinite(st.t):
        return False
    return True


def run_one(
    *,
    seed: int,
    g: float,
    eps: float,
    dt: float,
    n_steps: int,
    gap_deg: float,
    require_coh: bool,
    coh_min: float,
) -> dict:
    params = ModelParams(eps=float(eps), g=float(g))
    model = TriOctaPhaseLockModel(params)
    st = init_state(seed)

    # minimal SIMS recorder
    sims = SIMSDiagnostics(theta_used=0.0)

    # GapGate-like edge trigger
    gap_rad = math.radians(float(gap_deg))
    gate_half = 0.5 * gap_rad
    in_gate_prev = False

    finite_last_step = -1
    t_end = -1

    for step_i in range(int(n_steps)):
        # Advance one step
        model.step(st, dt=float(dt))

        finite = is_finite_state(st)
        sims.update_step(step_i, finite=finite)

        if finite:
            finite_last_step = step_i

        # Compute Phi_coll and coherence magnitude
        # triad_coherence returns (S_mag, Phi_coll, extras)
        S_mag, Phi_coll, _ = triad_coherence(st.Omega)
        S_mag = float(S_mag)
        Phi_coll = float(Phi_coll)

        # GapGate condition: within gap of any of six rays
        d = ray_distance(Phi_coll, n_rays=6)
        in_gate = (d <= gate_half)

        if require_coh:
            in_gate = in_gate and (S_mag >= float(coh_min))

        # Fire on entering the gate (edge-triggered) to keep events sparse
        if in_gate and (not in_gate_prev) and finite:
            sims.on_emit(step_i, n_events=1)

        in_gate_prev = in_gate

        t_end = step_i
        if not finite:
            break

    # finalize run-level sims row
    sims_row = sims.as_dict(t_end=t_end)

    out = {
        "seed": int(seed),
        "g": float(g),
        "eps": float(eps),
        "dt": float(dt),
        "n_steps": int(n_steps),
        "gap_deg": float(gap_deg),
        "require_coh": int(require_coh),
        "coh_min": float(coh_min),
        "finite_last_step": int(finite_last_step),
        **sims_row,
    }
    return out


def write_rows_csv(path: str, rows: List[dict]) -> None:
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    write_header = not os.path.exists(path)
    with open(path, "a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        if write_header:
            w.writeheader()
        for r in rows:
            w.writerow(r)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out_dir", type=str, default="outputs_sims_minimal")
    ap.add_argument("--seeds", nargs="+", required=True, help="e.g. 0-99 or 0 1 2")
    ap.add_argument("--g", nargs="+", required=True)
    ap.add_argument("--eps", nargs="+", required=True)
    ap.add_argument("--dt", type=float, required=True)
    ap.add_argument("--steps", type=int, default=40000)

    ap.add_argument("--gap_deg", type=float, default=24.0)
    ap.add_argument("--require_coh", action="store_true")
    ap.add_argument("--coh_min", type=float, default=0.8)

    args = ap.parse_args()

    seeds = parse_int_list(args.seeds)
    gs = parse_float_list(args.g)
    epss = parse_float_list(args.eps)

    out_csv = os.path.join(args.out_dir, "summary_all.csv")

    rows: List[dict] = []
    for seed in seeds:
        for g in gs:
            for eps in epss:
                row = run_one(
                    seed=seed,
                    g=g,
                    eps=eps,
                    dt=float(args.dt),
                    n_steps=int(args.steps),
                    gap_deg=float(args.gap_deg),
                    require_coh=bool(args.require_coh),
                    coh_min=float(args.coh_min),
                )
                rows.append(row)

                # stream writes to avoid losing progress on long runs
                write_rows_csv(out_csv, [row])
                rows.clear()

    print(f"Wrote: {out_csv}")


if __name__ == "__main__":
    main()
