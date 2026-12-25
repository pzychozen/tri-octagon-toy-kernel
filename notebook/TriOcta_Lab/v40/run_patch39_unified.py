# run_patch39_unified.py
from __future__ import annotations

import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from definitions import compute_jeff_from_omega

from phase_triad_sync import apply_phase_triad_sync, triad_coherence
from seed_emission import GapGate, check_emission, make_payload
from trajectory_logging import write_trajectory_log

# Optional external entity world (decoupled)
try:
    from seed_entities import SeedWorld
except Exception:
    SeedWorld = None  # type: ignore


def _wrap_angle_pi(a: float) -> float:
    return (a + math.pi) % (2.0 * math.pi) - math.pi


def detect_slip(phi_prev: float, phi_now: float, slip_tol: float = 0.25) -> Optional[int]:
    """
    Detect a triadic slip: ΔΦ ≈ ±2π/3.
    Returns +1 for +2π/3, -1 for -2π/3, None otherwise.
    """
    d = _wrap_angle_pi(phi_now - phi_prev)
    target = 2.0 * math.pi / 3.0
    if abs(d - target) <= slip_tol:
        return +1
    if abs(d + target) <= slip_tol:
        return -1
    return None


def is_finite_state(state: ModelState) -> bool:
    try:
        Om = np.asarray(state.Omega, dtype=np.complex128).reshape(3)
        if not np.all(np.isfinite(Om.real)) or not np.all(np.isfinite(Om.imag)):
            return False
        # If your state has Z / other arrays, add checks here.
        return True
    except Exception:
        return False


def _init_omega0(seed: int, scale: float = 0.1) -> np.ndarray:
    rng = np.random.default_rng(seed)
    return scale * (rng.standard_normal(3) + 1j * rng.standard_normal(3))


@dataclass
class RunCfg:
    seed: int
    gap_center0: float
    gap_center1: float
    gap_center2: float
    eps: float
    g: float
    dt: float
    steps: int
    k_mode: str
    k_alpha: float

    lambda_phase: float

    # emission trigger config
    n_sectors: int
    gap_center_deg: float
    gap_width_deg: float
    require_coherence: bool
    coherence_min: float
    emission_mode: str  # "partial" or "coherent"

    # slip config
    slip_tol: float
    jeff_zero: float

    # logging
    log_stride: int

    # optional external seeds
    spawn_external: bool
    seed_speed: float
    seed_drag: float
    seed_trail_len: int


def run_one(cfg: RunCfg, outdir: Path) -> None:
    outdir.mkdir(parents=True, exist_ok=True)

    # ---- outputs
    perstep_csv = outdir / f"perstep_seed{cfg.seed}.csv"
    events_csv = outdir / f"events_seed{cfg.seed}.csv"
    summary_csv = outdir / "summary.csv"

    # ---- model init
    k_vals = default_k_triplet(mode=cfg.k_mode, alpha=cfg.k_alpha)
    params = ModelParams(eps=cfg.eps, g=cfg.g, k_vals=k_vals)
    params.lambda_phase = float(cfg.lambda_phase)
    model = TriOctaPhaseLockModel(params)

    state = ModelState(Omega=_init_omega0(cfg.seed, scale=0.1).copy())

    # ---- trigger gate
    # build 3 per-channel gates (same width etc, different centers)
    gates = [
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center0, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center1, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center2, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
    ]

    # ---- optional external seed world
    world = None
    if cfg.spawn_external:
        if SeedWorld is None:
            raise RuntimeError("seed_entities.py not importable, but --spawn_external was set.")
        world = SeedWorld(dt=1.0, drag=cfg.seed_drag, trail_len=cfg.seed_trail_len)

    # ---- trackers
    phi_prev: Optional[float] = None
    slip_count = 0
    slip_plus = 0
    slip_minus = 0
    slips_near_jeff0 = 0

    emit_events_total = 0
    emit_sync3 = 0
    emit_partial = 0
    emit_none = 0
    emitted_channels_counts = {0: 0, 1: 0, 2: 0}

    finite_last_step = -1

    # ---- CSV writers
    perstep_fields = [
        "seed","step","phi_index",
        "finite",
        "S_mag","Phi_coll",
        "J_eff","kappa",
        "Omega0_re","Omega0_im","Omega1_re","Omega1_im","Omega2_re","Omega2_im",
        "slip","slip_near_jeff0",
        "emit","emit_n","emit_channels",
    ]
    events_fields = [
        "seed","step","phi_index",
        "event_type",  # "slip" or "emit"
        "channel",     # for emission events; blank for slip
        "S_mag","Phi_coll","J_eff","kappa",
    ]

    def open_writer(path: Path, fields: List[str]) -> Tuple[csv.DictWriter, Any]:
        f = path.open("w", newline="", encoding="utf-8")
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        return w, f

    w_step, f_step = open_writer(perstep_csv, perstep_fields)
    w_evt, f_evt = open_writer(events_csv, events_fields)

    try:
        for _ in range(int(cfg.steps)):
            # ---- core dynamics
            model.step(state, dt=cfg.dt)

            step_i = int(getattr(state, "step_i", getattr(state, "step", 0)))
            phi_index = int(getattr(state, "phi_index", -1))

            finite = is_finite_state(state)
            if finite:
                finite_last_step = step_i

            Om = np.asarray(state.Omega, dtype=np.complex128).reshape(3)
            kappa = float(np.linalg.norm(Om))
            J = float(compute_jeff_from_omega(Om))

            # ---- coherence
            S_mag, Phi_coll, _ = triad_coherence(Om)

            # ---- slip detection
            slip = None
            slip_near_jeff0 = False
            if finite and phi_prev is not None:
                s = detect_slip(phi_prev, Phi_coll, slip_tol=cfg.slip_tol)
                if s is not None:
                    slip = int(s)
                    slip_count += 1
                    if slip == +1:
                        slip_plus += 1
                    else:
                        slip_minus += 1
                    slip_near_jeff0 = abs(J) <= cfg.jeff_zero
                    if slip_near_jeff0:
                        slips_near_jeff0 += 1

                    w_evt.writerow({
                        "seed": cfg.seed, "step": step_i, "phi_index": phi_index,
                        "event_type": "slip", "channel": "",
                        "S_mag": S_mag, "Phi_coll": Phi_coll, "J_eff": J, "kappa": kappa
                    })

            if finite:
                phi_prev = Phi_coll

            # ---- emission trigger (per-channel gates; allows none/1/2/3)
            # Evaluate each channel against its own gate and collect emitting channels.
            channels: List[int] = []
            dec_ref: Optional[Dict[str, Any]] = None  # keep one decision object for payload keys

            for ch in (0, 1, 2):
                dec_ch = check_emission(state, gates[ch])  # returns {"emit", "channels", "theta", "S_mag", "Phi_coll"}
                if dec_ref is None:
                    dec_ref = dec_ch  # reuse for payload fields if needed

                # In "partial" mode, dec_ch["channels"] includes 'ch' if that channel is inside its gate.
                if ch in dec_ch["channels"]:
                    channels.append(ch)

            emit = len(channels) > 0

            if not emit:
                emit_none += 1
            else:
                emit_events_total += 1
                if len(channels) == 3:
                    emit_sync3 += 1
                else:
                    emit_partial += 1

                for ch in channels:
                    emitted_channels_counts[int(ch)] += 1

                    # optional: external entity spawn (still decoupled)
                    if world is not None:
                        payload = make_payload(state, int(ch), extra={
                            "S_mag": float(S_mag),
                            "Phi_coll": float(Phi_coll),
                            "J_eff": float(J),
                        })

                        ch_i = int(ch)

                        # --- base axis direction (keeps old behavior)
                        axis = np.zeros(3, dtype=float)
                        axis[ch_i] = 1.0

                        # --- tiny structural "lane probe" in a plane perpendicular to the channel axis
                        # Use Phi_coll to pick an angle IN THAT PLANE.
                        theta = float(Phi_coll)

                        if ch_i == 0:
                            # channel 0 axis = +X, perpendicular plane is YZ
                            perp = np.array([0.0, np.cos(theta), np.sin(theta)], dtype=float)
                        elif ch_i == 1:
                            # channel 1 axis = +Y, perpendicular plane is XZ
                            perp = np.array([np.cos(theta), 0.0, np.sin(theta)], dtype=float)
                        else:
                            # channel 2 axis = +Z, perpendicular plane is XY
                            perp = np.array([np.cos(theta), np.sin(theta), 0.0], dtype=float)

                        # strength of probe (small!)
                        eps_lane = 0.10  # try 0.05–0.20 later if needed

                        v = axis + eps_lane * perp
                        n = float(np.linalg.norm(v))
                        if n > 0.0:
                            v = v / n

                        vel = cfg.seed_speed * v

                        # Spawn external entity (SeedWorld stores vel and integrates it)
                        world.spawn(
                            born_step=step_i,
                            channel=ch_i,
                            pos=np.zeros(3, dtype=float),
                            vel=vel,
                            payload=payload,
                        )

                    w_evt.writerow({
                        "seed": cfg.seed, "step": step_i, "phi_index": phi_index,
                        "event_type": "emit", "channel": int(ch),
                        "S_mag": float(S_mag), "Phi_coll": float(Phi_coll),
                        "J_eff": float(J), "kappa": float(kappa)
                    })


            if world is not None:
                world.step()

            # ---- per-step logging (use stride to keep files sane)
            if cfg.log_stride > 0 and (step_i % cfg.log_stride == 0):
                w_step.writerow({
                    "seed": cfg.seed,
                    "step": step_i,
                    "phi_index": phi_index,
                    "finite": finite,
                    "S_mag": S_mag,
                    "Phi_coll": Phi_coll,
                    "J_eff": J,
                    "kappa": kappa,
                    "Omega0_re": float(Om[0].real), "Omega0_im": float(Om[0].imag),
                    "Omega1_re": float(Om[1].real), "Omega1_im": float(Om[1].imag),
                    "Omega2_re": float(Om[2].real), "Omega2_im": float(Om[2].imag),
                    "slip": "" if slip is None else slip,
                    "slip_near_jeff0": "" if slip is None else slip_near_jeff0,
                    "emit": emit,
                    "emit_n": len(channels),
                    "emit_channels": ",".join(str(c) for c in channels),
                })

    finally:
        f_step.close()
        f_evt.close()

    # ---- append run summary row
    summary_fields = [
        "seed","eps","g","dt","steps","k_mode","k_alpha","lambda_phase",
        "finite_last_step",
        "slip_count","slip_plus","slip_minus","slips_near_jeff0",
        "emit_events_total","emit_sync3","emit_partial","emit_none",
        "emit_ch0","emit_ch1","emit_ch2",
        "gap_center_deg","gap_width_deg","require_coherence","coherence_min","emission_mode",
        "slip_tol","jeff_zero",
        "log_stride",
    ]
    row = {
        "seed": cfg.seed, "eps": cfg.eps, "g": cfg.g, "dt": cfg.dt, "steps": cfg.steps,
        "k_mode": cfg.k_mode, "k_alpha": cfg.k_alpha, "lambda_phase": cfg.lambda_phase,
        "finite_last_step": finite_last_step,
        "slip_count": slip_count, "slip_plus": slip_plus, "slip_minus": slip_minus,
        "slips_near_jeff0": slips_near_jeff0,
        "emit_events_total": emit_events_total, "emit_sync3": emit_sync3,
        "emit_partial": emit_partial, "emit_none": emit_none,
        "emit_ch0": emitted_channels_counts[0],
        "emit_ch1": emitted_channels_counts[1],
        "emit_ch2": emitted_channels_counts[2],
        "gap_center_deg": cfg.gap_center_deg, "gap_width_deg": cfg.gap_width_deg,
        "require_coherence": cfg.require_coherence, "coherence_min": cfg.coherence_min,
        "emission_mode": cfg.emission_mode,
        "slip_tol": cfg.slip_tol, "jeff_zero": cfg.jeff_zero,
        "log_stride": cfg.log_stride,
    }

    write_header = not summary_csv.exists()
    with summary_csv.open("a", newline="", encoding="utf-8") as f_sum:
        w = csv.DictWriter(f_sum, fieldnames=summary_fields)
        if write_header:
            w.writeheader()
        w.writerow(row)
        # ---- trajectory classification logging (one row per spawned external entity)
        if world is not None:
            meta = {
                "seed": cfg.seed,
                "lambda_phase": cfg.lambda_phase,
                "eps": cfg.eps,
                "g": cfg.g,
                "dt": cfg.dt,
                "steps": cfg.steps,
            }
            write_trajectory_log(
                world,
                out_path=str(outdir / f"seed_trajectories_seed{cfg.seed}.csv"),
                run_meta=meta,
            )

    print(f"[OK] seed={cfg.seed} -> {outdir}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", type=str, default="outputs_patch39_unified")

    ap.add_argument("--seed_lo", type=int, default=0)
    ap.add_argument("--seed_hi", type=int, default=3)
    
    ap.add_argument("--gap_center0", type=float, default=0.0)
    ap.add_argument("--gap_center1", type=float, default=7.0)
    ap.add_argument("--gap_center2", type=float, default=-7.0)

    ap.add_argument("--eps", type=float, default=0.05)
    ap.add_argument("--g", type=float, default=0.20)
    ap.add_argument("--dt", type=float, default=0.05)
    ap.add_argument("--steps", type=int, default=20000)

    ap.add_argument("--k_mode", type=str, default="theta_soft")
    ap.add_argument("--k_alpha", type=float, default=1.0)

    ap.add_argument("--lambda_phase", type=float, default=0.0)

    # emission trigger
    ap.add_argument("--n_sectors", type=int, default=24)
    ap.add_argument("--gap_center_deg", type=float, default=0.0)
    ap.add_argument("--gap_width_deg", type=float, default=5.0)
    ap.add_argument("--require_coherence", action="store_true")
    ap.add_argument("--coherence_min", type=float, default=0.65)
    ap.add_argument("--emission_mode", type=str, default="partial", choices=["partial", "coherent"])

    # slips
    ap.add_argument("--slip_tol", type=float, default=0.25)
    ap.add_argument("--jeff_zero", type=float, default=1e-6)

    # logging
    ap.add_argument("--log_stride", type=int, default=10)

    # external entities
    ap.add_argument("--spawn_external", action="store_true")
    ap.add_argument("--seed_speed", type=float, default=1.0)
    ap.add_argument("--seed_drag", type=float, default=0.02)
    ap.add_argument("--seed_trail_len", type=int, default=200)

    args = ap.parse_args()

    outdir = Path(args.outdir)

    for seed in range(args.seed_lo, args.seed_hi + 1):
        cfg = RunCfg(
            seed=seed,
            gap_center0=args.gap_center0,
            gap_center1=args.gap_center1,
            gap_center2=args.gap_center2,
            eps=args.eps, g=args.g, dt=args.dt, steps=args.steps,
            k_mode=args.k_mode, k_alpha=args.k_alpha,
            lambda_phase=args.lambda_phase,
            n_sectors=args.n_sectors,
            gap_center_deg=args.gap_center_deg,
            gap_width_deg=args.gap_width_deg,
            require_coherence=bool(args.require_coherence),
            coherence_min=args.coherence_min,
            emission_mode=args.emission_mode,
            slip_tol=args.slip_tol,
            jeff_zero=args.jeff_zero,
            log_stride=args.log_stride,
            spawn_external=bool(args.spawn_external),
            seed_speed=args.seed_speed,
            seed_drag=args.seed_drag,
            seed_trail_len=args.seed_trail_len,
        )
        run_one(cfg, outdir)

if __name__ == "__main__":
    main()
