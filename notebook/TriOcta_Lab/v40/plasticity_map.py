#!/usr/bin/env python3
"""
plasticity_map.py

Maps the "plasticity window" (early high-turning phase) across parameter space
WITHOUT modifying core dynamics.

Outputs one CSV row per run with:
- last time v_rec exceeds absolute thresholds (e.g. 0.8, 0.9)
- counts above thresholds
- late-time v_rec plateau statistics
"""

from __future__ import annotations

import argparse
import os
import numpy as np
import pandas as pd

# ---- robust imports (adjust only if your repo names differ) ----
from constants_selector import default_k_triplet
from definitions import compute_recursive_velocity_geom
from geometry_3d import history_Zvec_to_xyz

# model core
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel


def run_once(seed: int, eps: float, g: float, k3_scale: float, dt: float, steps: int) -> dict:
    rng = np.random.default_rng(int(seed))
    k_vals = default_k_triplet(float(k3_scale))

    params = ModelParams(eps=float(eps), g=float(g), k_vals=k_vals)

    Omega0 = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    Omega0 /= (np.linalg.norm(Omega0) + 1e-12)

    state0 = ModelState(Omega0)
    model = TriOctaPhaseLockModel(params)
    hist = model.run(state0, n_steps=int(steps), dt=float(dt))

    hist = dict(hist)
    hist["_meta"] = dict(seed=int(seed), eps=float(eps), g=float(g), k3_scale=float(k3_scale), dt=float(dt), steps=int(steps))
    return hist


def safe_xyz(hist: dict, z_key: str):
    try:
        return history_Zvec_to_xyz(hist, key=z_key)
    except Exception:
        return history_Zvec_to_xyz(hist, key="Z_vec")
     

def parse_int_ranges(items):
    out = []
    for it in items:
        if "-" in it:
            a, b = it.split("-", 1)
            a = int(a); b = int(b)
            step = 1 if b >= a else -1
            out.extend(list(range(a, b + step, step)))
        else:
            out.append(int(it))
    return out


def plasticity_metrics(v_rec: np.ndarray, dt: float, thr: float) -> tuple[float, int]:
    """
    v_rec length ~ steps-1.
    Returns (t_last_above_thr, n_above_thr).
    If never above thr, t_last_above_thr = 0.0 and n_above_thr = 0.
    """
    v = np.asarray(v_rec, dtype=float)
    idx = np.where(np.isfinite(v) & (v >= float(thr)))[0]
    if idx.size == 0:
        return 0.0, 0
    last_i = int(idx.max())
    # v_rec index i corresponds roughly to time t = (i+1)*dt
    t_last = float((last_i + 1) * dt)
    return t_last, int(idx.size)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", nargs="+", type=str, required=True)
    ap.add_argument("--eps", nargs="+", type=float, required=True)
    ap.add_argument("--g", nargs="+", type=float, required=True)
    ap.add_argument("--k3", nargs="+", type=float, required=True, help="k3_scale list")
    ap.add_argument("--dt", type=float, required=True)
    ap.add_argument("--steps", type=int, default=2000)

    ap.add_argument("--z_key", choices=["Z_total", "Z_macro", "Z_chiral"], default="Z_total")
    ap.add_argument("--include_dkappa", action="store_true")

    ap.add_argument("--thr", nargs="+", type=float, default=[0.8, 0.9], help="absolute v_rec thresholds")
    ap.add_argument("--late_frac", type=float, default=0.5, help="fraction of run treated as 'late' for plateau stats")
    ap.add_argument("--out", type=str, default="plasticity_map.csv")
    args = ap.parse_args()

    rows = []
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)

    for seed in parse_int_ranges(args.seeds):
        for eps in args.eps:
            for g in args.g:
                for k3 in args.k3:
                    hist = run_once(seed=seed, eps=eps, g=g, k3_scale=k3, dt=args.dt, steps=args.steps)

                    # compute v_rec (directional)
                    v_rec = compute_recursive_velocity_geom(
                        hist,
                        z_key=args.z_key,
                        w_kappa=(1.0 if args.include_dkappa else 0.0),
                    )
                    v_rec = np.asarray(v_rec, dtype=float)

                    # basic Z extents (optional but often illuminating)
                    xz, yz, zz = safe_xyz(hist, args.z_key)
                    r = np.sqrt(np.asarray(xz, float)**2 + np.asarray(yz, float)**2 + np.asarray(zz, float)**2)
                    r_fin = r[np.isfinite(r)]
                    z_radius = float(np.max(r_fin)) if r_fin.size else np.nan
                    z_radius_finite_frac = float(np.isfinite(r).mean())

                    r = np.sqrt(np.asarray(xz, float)**2 + np.asarray(yz, float)**2 + np.asarray(zz, float)**2)

                    # raw (can be inf)
                    z_radius_max = float(np.nanmax(r))

                    # finite-only
                    r_fin = r[np.isfinite(r)]
                    z_radius_max_finite = float(np.max(r_fin)) if r_fin.size else np.nan

                    z_radius_finite_frac = float(np.isfinite(r).mean())

                    # --- plateau stats over the finite suffix only ---
                    v = np.asarray(v_rec, dtype=float)

                    finite_idx = np.where(np.isfinite(v))[0]
                    if finite_idx.size == 0:
                        vrec_plateau_median = np.nan
                        vrec_plateau_p95 = np.nan
                        vrec_plateau_n = 0
                    else:
                        last_f = int(finite_idx.max())          # last finite v_rec index
                        v_fin = v[: last_f + 1]                 # finite prefix (may still contain gaps; we mask below)
                        v_fin = v_fin[np.isfinite(v_fin)]

                        if v_fin.size == 0:
                            vrec_plateau_median = np.nan
                            vrec_plateau_p95 = np.nan
                            vrec_plateau_n = 0
                        else:
                            # take last late_frac of the *finite* series
                            late_start = int((1.0 - float(args.late_frac)) * len(v_fin))
                            late_seg = v_fin[late_start:]
                            vrec_plateau_median = float(np.median(late_seg))
                            vrec_plateau_p95 = float(np.percentile(late_seg, 95))
                            vrec_plateau_n = int(late_seg.size)

                    row = {
                        "seed": int(seed),
                        "eps": float(eps),
                        "g": float(g),
                        "k3_scale": float(k3),
                        "dt": float(args.dt),
                        "steps": int(args.steps),
                        "z_key": args.z_key,
                        "include_dkappa": bool(args.include_dkappa),

                        # keep both so you can see when it hits inf
                        "z_radius_max": z_radius_max,
                        "z_radius_max_finite": z_radius_max_finite,
                        "z_radius_finite_frac": z_radius_finite_frac,

                        "vrec_plateau_median": vrec_plateau_median,
                        "vrec_plateau_p95": vrec_plateau_p95,
                        "vrec_plateau_n": int(vrec_plateau_n),
                    }


                    # plasticity window for each threshold
                    for thr in args.thr:
                        t_last, n_above = plasticity_metrics(v_rec, dt=args.dt, thr=thr)
                        row[f"t_last_vrec_ge_{thr:g}"] = t_last
                        row[f"n_vrec_ge_{thr:g}"] = n_above

                    rows.append(row)

    df = pd.DataFrame(rows)
    df.to_csv(args.out, index=False)
    print(f"[ok] wrote {len(df)} rows -> {args.out}")


if __name__ == "__main__":
    main()
