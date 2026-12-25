# run_seed_emission_sweep_csv.py
from __future__ import annotations

import argparse
import csv
from dataclasses import asdict
from pathlib import Path
import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from definitions import compute_jeff_from_omega


def _init_omega0(seed: int, scale: float = 0.1) -> np.ndarray:
    rng = np.random.default_rng(seed)
    return scale * (rng.standard_normal(3) + 1j * rng.standard_normal(3))


def wrap_deg(x: float) -> float:
    # map to (-180, 180]
    y = (x + 180.0) % 360.0 - 180.0
    return y


def in_gap(theta_deg: float, center_deg: float, width_deg: float) -> bool:
    # theta, center in degrees; width is half-width
    d = wrap_deg(theta_deg - center_deg)
    return abs(d) <= width_deg


def triad_coherence_S(Omega: np.ndarray) -> float:
    # Match your seed_emission S-magnitude idea: use normalized phase sum
    # (If your repo already defines S, use that instead.)
    phi = np.angle(Omega)
    z = np.exp(1j * 3.0 * phi)
    S = (z[0] + z[1] + z[2]) / 3.0
    return float(np.abs(S))


def run_sweep(
    *,
    seed_lo: int,
    seed_hi: int,
    eps: float,
    g: float,
    dt: float,
    n_steps: int,
    gap_width_deg: float,
    gap_centers_deg: tuple[float, float, float],
    require_coherence: bool,
    S_thresh: float,
    # regeneration hypothesis (structural, not timer)
    regen_enabled: bool,
    regen_require_coherence: bool,
    regen_S_thresh: float,
    regen_phi_index_whitelist: list[int],
    outdir: Path,
) -> None:
    outdir.mkdir(parents=True, exist_ok=True)

    detach_csv = outdir / "detach_events.csv"
    summary_csv = outdir / "seed_summary.csv"

    # Model params
    k_vals = default_k_triplet(mode="theta_soft", alpha=1.0)
    params = ModelParams(eps=eps, g=g, k_vals=k_vals)

    with detach_csv.open("w", newline="", encoding="utf-8") as f_det, \
         summary_csv.open("w", newline="", encoding="utf-8") as f_sum:

        w_det = csv.writer(f_det)
        w_det.writerow([
            "seed","step","channel","phi_index",
            "S_mag","J_eff","kappa",
            "theta0_deg","theta1_deg","theta2_deg",
            "Omega0_re","Omega0_im","Omega1_re","Omega1_im","Omega2_re","Omega2_im",
            "event_type"  # "detach" or "regen"
        ])

        w_sum = csv.writer(f_sum)
        w_sum.writerow([
            "seed","n_steps",
            "detach_count_ch0","detach_count_ch1","detach_count_ch2","detach_count_total",
            "first_detach_step","last_detach_step",
            "sync3_events","partial_events",
            "regen_count_total",
        ])

        for seed in range(seed_lo, seed_hi + 1):
            model = TriOctaPhaseLockModel(params)
            Omega0 = _init_omega0(seed, scale=0.1)
            state = ModelState(Omega=Omega0.copy())

            attached = {0: True, 1: True, 2: True}

            detach_counts = {0: 0, 1: 0, 2: 0}
            regen_count_total = 0
            first_detach_step = None
            last_detach_step = None
            sync3_events = 0
            partial_events = 0

            # dedupe: one detach per (step,ch) and one regen per (step,ch)
            did_detach = set()
            did_regen = set()

            for _ in range(int(n_steps)):
                model.step(state)
                step_i = int(getattr(state, "step", 0))
                phi_index = int(getattr(state, "phi_index", -1))

                Om = np.asarray(state.Omega, dtype=np.complex128).reshape(3)
                kappa = float(np.linalg.norm(Om))
                J = float(compute_jeff_from_omega(Om))

                # channel angles in degrees (you may prefer your own theta definition)
                theta_deg = np.degrees(np.angle(Om))
                S_mag = triad_coherence_S(Om)

                # --- Structural regeneration hypothesis (optional) ---
                if regen_enabled:
                    ok_S = (S_mag >= regen_S_thresh) if regen_require_coherence else True
                    ok_phi = (phi_index in regen_phi_index_whitelist) if regen_phi_index_whitelist else True
                    if ok_S and ok_phi:
                        for ch in (0,1,2):
                            if not attached[ch]:
                                key = (step_i, ch)
                                if key in did_regen:
                                    continue
                                did_regen.add(key)
                                attached[ch] = True
                                regen_count_total += 1
                                w_det.writerow([
                                    seed, step_i, ch, phi_index,
                                    S_mag, J, kappa,
                                    float(theta_deg[0]), float(theta_deg[1]), float(theta_deg[2]),
                                    float(Om[0].real), float(Om[0].imag),
                                    float(Om[1].real), float(Om[1].imag),
                                    float(Om[2].real), float(Om[2].imag),
                                    "regen"
                                ])

                # --- Detachment (asymmetric per-channel gate) ---
                if require_coherence and (S_mag < S_thresh):
                    continue

                emit_channels = []
                for ch in (0,1,2):
                    if not attached[ch]:
                        continue
                    if in_gap(float(theta_deg[ch]), gap_centers_deg[ch], gap_width_deg):
                        emit_channels.append(ch)

                if not emit_channels:
                    continue

                # classify event: sync3 vs partial
                if len(emit_channels) == 3:
                    sync3_events += 1
                else:
                    partial_events += 1

                for ch in emit_channels:
                    key = (step_i, ch)
                    if key in did_detach:
                        continue
                    did_detach.add(key)

                    attached[ch] = False
                    detach_counts[ch] += 1

                    if first_detach_step is None:
                        first_detach_step = step_i
                    last_detach_step = step_i

                    w_det.writerow([
                        seed, step_i, ch, phi_index,
                        S_mag, J, kappa,
                        float(theta_deg[0]), float(theta_deg[1]), float(theta_deg[2]),
                        float(Om[0].real), float(Om[0].imag),
                        float(Om[1].real), float(Om[1].imag),
                        float(Om[2].real), float(Om[2].imag),
                        "detach"
                    ])

            w_sum.writerow([
                seed, n_steps,
                detach_counts[0], detach_counts[1], detach_counts[2], sum(detach_counts.values()),
                -1 if first_detach_step is None else first_detach_step,
                -1 if last_detach_step is None else last_detach_step,
                sync3_events, partial_events,
                regen_count_total
            ])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed_lo", type=int, default=0)
    ap.add_argument("--seed_hi", type=int, default=32)

    ap.add_argument("--eps", type=float, default=0.05)
    ap.add_argument("--g", type=float, default=0.20)
    ap.add_argument("--dt", type=float, default=0.05)
    ap.add_argument("--n_steps", type=int, default=50000)

    ap.add_argument("--gap_width_deg", type=float, default=5.0)
    ap.add_argument("--gap_center0", type=float, default=0.0)
    ap.add_argument("--gap_center1", type=float, default=7.0)
    ap.add_argument("--gap_center2", type=float, default=-7.0)

    ap.add_argument("--require_coherence", action="store_true")
    ap.add_argument("--S_thresh", type=float, default=0.999)

    ap.add_argument("--regen_enabled", action="store_true")
    ap.add_argument("--regen_require_coherence", action="store_true")
    ap.add_argument("--regen_S_thresh", type=float, default=0.999)
    ap.add_argument("--regen_phi_whitelist", type=str, default="")  # e.g. "2,4,10"
    ap.add_argument("--outdir", type=str, default="outputs_seed_emission_sweep")

    args = ap.parse_args()
    whitelist = []
    if args.regen_phi_whitelist.strip():
        whitelist = [int(x.strip()) for x in args.regen_phi_whitelist.split(",") if x.strip()]

    run_sweep(
        seed_lo=args.seed_lo,
        seed_hi=args.seed_hi,
        eps=args.eps,
        g=args.g,
        dt=args.dt,
        n_steps=args.n_steps,
        gap_width_deg=args.gap_width_deg,
        gap_centers_deg=(args.gap_center0, args.gap_center1, args.gap_center2),
        require_coherence=args.require_coherence,
        S_thresh=args.S_thresh,
        regen_enabled=args.regen_enabled,
        regen_require_coherence=args.regen_require_coherence,
        regen_S_thresh=args.regen_S_thresh,
        regen_phi_index_whitelist=whitelist,
        outdir=Path(args.outdir),
    )


if __name__ == "__main__":
    main()
