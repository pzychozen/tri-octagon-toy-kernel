# wide_scan_triocta.py
# ============================================================
# Wide parameter scan runner for TriOcta toy model (v3.5+)
#
# Purpose:
#   - Run broad sweeps (5–10× "reasonable" ranges)
#   - Record compact, meaningful summary rows into a CSV
#   - Early-abort unstable runs but still write flags
#
# Determinism:
#   - Every run uses explicit seed (Patch #1 invariant)
#   - Outputs include run_id + params_hash via provenance.make_run_meta
#
# Windows multiprocessing:
#   - Worker function MUST be top-level (pickleable).
#
# Usage example:
#   python wide_scan_triocta.py --n_points 5000 --seeds_per_point 8 --workers 12 \
#       --n_steps 2000 --dt 0.05 --out outputs/wide_scan_triocta.csv
# ============================================================

from __future__ import annotations

import argparse
import csv
import os
import math
import multiprocessing as mp
from typing import Dict, Any, Tuple, List

import numpy as np

mp.freeze_support()  # Windows support

from provenance import make_run_meta
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from physics_sampler import sample_physics_observables
from definitions import compute_recursive_velocity_geom

VERSION = "3.5"

# -----------------------
# Pure helpers
# -----------------------

def corridor_entropy(phi_index: np.ndarray, n_corridors: int = 12) -> float:
    phi = np.asarray(phi_index, dtype=int) % n_corridors
    hist = np.bincount(phi, minlength=n_corridors).astype(float)
    s = hist.sum()
    if s <= 0:
        return 0.0
    p = hist / s
    p = p[p > 0]
    return float(-(p * np.log(p)).sum()) if p.size else 0.0

def tail_stats(x: np.ndarray, tail_frac: float = 0.5) -> Tuple[float, float]:
    x = np.asarray(x)
    if x.size == 0:
        return float("nan"), float("nan")
    k = max(0, int(math.floor((1.0 - tail_frac) * x.size)))
    tail = x[k:]
    return float(np.mean(tail)), float(np.std(tail))

def pctl(x: np.ndarray, q: float) -> float:
    x = np.asarray(x)
    if x.size == 0:
        return float("nan")
    return float(np.percentile(x, q))

def stable_flags(history: Dict[str, Any], obs: Dict[str, Any]) -> Dict[str, Any]:
    flags: Dict[str, Any] = {}
    # NaN/Inf checks (be defensive if keys are missing)
    kappa = np.asarray(history.get("kappa", []), dtype=float)
    z = np.asarray(history.get("z", []), dtype=float)
    J = np.asarray(obs.get("J_eff", []), dtype=float)

    flags["has_nan"] = int(
        (kappa.size and (not np.isfinite(kappa).all()))
        or (z.size and (not np.isfinite(z).all()))
        or (J.size and (not np.isfinite(J).all()))
    )

    # Blowups (very generous; tighten later)
    flags["kappa_runaway"] = int(kappa.size and (np.nanmax(np.abs(kappa)) > 1e3))
    flags["z_runaway"] = int(z.size and (np.nanmax(np.abs(z)) > 1e3))

    Omega = np.asarray(history.get("Omega", []))
    if Omega is None or Omega.size == 0:
        flags["omega_blowup"] = 0
    else:
        om_norm = np.linalg.norm(Omega, axis=1)
        flags["omega_blowup"] = int(np.nanmax(om_norm) > 1e3)

    return flags

# -----------------------
# One-run simulation + summary
# -----------------------

def run_one(params_dict: Dict[str, Any], seed: int, n_steps: int, dt: float) -> Dict[str, Any]:
    """Run one TriOcta trajectory and return one CSV row of summary stats."""
    rng = np.random.default_rng(int(seed))

    # k-wells (base triplet + scale)
    k_vals = default_k_triplet(mode="theta_soft", alpha=float(params_dict["k_base_alpha"])).copy()
    k_vals[2] *= float(params_dict["k3_scale"])

    params = ModelParams(
        eps=float(params_dict["eps"]),
        g=float(params_dict["g"]),
        k_vals=k_vals,
        z_alpha=float(params_dict["z_alpha"]),
        z_beta=float(params_dict["z_beta"]),
        gamma=float(params_dict["gamma"]),
        lambda_vp=float(params_dict["lambda_vp"]),
        theta_lock=float(params_dict["theta_lock"]),
        phi_step_per_iter=int(params_dict["phi_step"]),
    )

    meta = make_run_meta(VERSION, int(seed), {**params_dict, "n_steps": int(n_steps), "dt": float(dt)})

    # initial condition (normalized)
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
    Omega0 /= np.linalg.norm(Omega0) + 1e-12

    state0 = ModelState(Omega=Omega0)
    model = TriOctaPhaseLockModel(params)

    history = model.run(state0, n_steps=n_steps, dt=dt)
    obs = sample_physics_observables(history)

    # v_rec geom on Z_total (deterministic)
    v_rec = compute_recursive_velocity_geom(history, z_key="Z_total", w_kappa=0.0)

    v_dZ = v_dphi = v_dcorr = v_dkappa = float("nan")
    try:
        v_rec2, comps = compute_recursive_velocity_geom(
            history, z_key="Z_total", include_dkappa=True, return_components=True
        )
        v_dZ = float(np.mean(comps.get("dZ", np.asarray([])))) if "dZ" in comps else float("nan")
        v_dphi = float(np.mean(comps.get("dphi", np.asarray([])))) if "dphi" in comps else float("nan")
        v_dcorr = float(np.mean(comps.get("dcorr", np.asarray([])))) if "dcorr" in comps else float("nan")
        v_dkappa = float(np.mean(comps.get("dkappa", np.asarray([])))) if "dkappa" in comps else float("nan")
    except Exception:
        pass

    # tail stats
    J = np.asarray(obs.get("J_eff", np.asarray([])))
    absJ = np.abs(J)
    J_mean, J_std = tail_stats(J)
    absJ_mean, absJ_std = tail_stats(absJ)

    phi = np.asarray(history.get("phi_index", []), dtype=int)
    switch_rate = float(np.mean(phi[1:] != phi[:-1])) if phi.size > 1 else 0.0
    phi_H = corridor_entropy(phi, n_corridors=12) if phi.size else 0.0

    # Z norms
    Zt = np.asarray(history.get("Z_total", history.get("Z_vec", [])))
    Zm = np.asarray(history.get("Z_macro", []))
    Zc = np.asarray(history.get("Z_chiral", []))

    Zt_norm = np.linalg.norm(Zt, axis=1) if Zt.ndim == 2 else np.asarray([])
    Zm_norm = np.linalg.norm(Zm, axis=1) if Zm.ndim == 2 else np.asarray([])
    Zc_norm = np.linalg.norm(Zc, axis=1) if Zc.ndim == 2 else np.asarray([])

    Zt_m, Zt_s = tail_stats(Zt_norm)
    Zm_m, Zm_s = tail_stats(Zm_norm)
    Zc_m, Zc_s = tail_stats(Zc_norm)

    # v_rec summary (all steps)
    v_mean, v_std = tail_stats(v_rec, tail_frac=0.0)
    v_p95 = pctl(v_rec, 95)
    v_max = float(np.max(v_rec)) if np.size(v_rec) else float("nan")

    flags = stable_flags(history, obs)

    row = {
        # provenance
        "run_id": meta.run_id,
        "seed": meta.seed,
        "version": meta.version,
        "timestamp_utc": meta.timestamp_utc,
        "params_hash": meta.params_hash,

        # params (flatten)
        **{k: params_dict[k] for k in sorted(params_dict.keys())},
        "n_steps": int(n_steps),
        "dt": float(dt),

        # J stats
        "J_mean_tail": J_mean,
        "J_std_tail": J_std,
        "absJ_mean_tail": absJ_mean,
        "absJ_std_tail": absJ_std,

        # corridor stats
        "corridor_switch_rate": switch_rate,
        "corridor_entropy": phi_H,

        # Z norms
        "Zt_norm_mean_tail": Zt_m,
        "Zt_norm_std_tail": Zt_s,
        "Zm_norm_mean_tail": Zm_m,
        "Zm_norm_std_tail": Zm_s,
        "Zc_norm_mean_tail": Zc_m,
        "Zc_norm_std_tail": Zc_s,

        # v_rec
        "vrec_mean": v_mean,
        "vrec_p95": v_p95,
        "vrec_max": v_max,
        "dZ_mean": v_dZ,
        "dphi_mean": v_dphi,
        "dcorr_mean": v_dcorr,
        "dkappa_mean": v_dkappa,

        # flags
        **flags,
    }
    return row

# -----------------------
# Parameter sampling (stress ranges)
# -----------------------

def sample_params(rng: np.random.Generator) -> Dict[str, Any]:
    """Sample one parameter point in a broad (5–10×) stress range."""
    def logu(lo, hi):
        return float(np.exp(rng.uniform(np.log(lo), np.log(hi))))
    def unif(lo, hi):
        return float(rng.uniform(lo, hi))

    eps = logu(5e-4, 5e-1)              # 0.0005 .. 0.5
    g = logu(1e-3, 2e1)                 # 0.001 .. 20
    k3_scale = logu(0.1, 10.0)          # 0.1 .. 10
    z_alpha = unif(0.0, 5.0)
    z_beta = unif(0.0, 5.0)

    # constants (toy exploration; keep within plausible bounds)
    gamma = logu(1e-3, 5.0)
    lambda_vp = unif(0.0, 2.0)
    theta_lock = unif(0.0, 2 * np.pi)
    phi_step = int(rng.integers(1, 6))  # 1..5
    k_base_alpha = unif(0.5, 2.0)

    return dict(
        eps=eps,
        g=g,
        k3_scale=k3_scale,
        z_alpha=z_alpha,
        z_beta=z_beta,
        gamma=gamma,
        lambda_vp=lambda_vp,
        theta_lock=theta_lock,
        phi_step=phi_step,
        k_base_alpha=k_base_alpha,
    )

# -----------------------
# CSV writer
# -----------------------

def write_rows(path: str, rows: List[Dict[str, Any]]) -> None:
    if not rows:
        return
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    fieldnames = list(rows[0].keys())
    file_exists = os.path.exists(path)
    with open(path, "a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        if not file_exists:
            w.writeheader()
        for r in rows:
            w.writerow(r)

# -----------------------
# Multiprocessing worker (top-level)
# -----------------------

def _task(job: Tuple[int, Dict[str, Any], int, int, float]) -> Dict[str, Any]:
    """Pickle-safe worker for Windows."""
    job_id, params_dict, seed, n_steps, dt = job
    row = run_one(params_dict, seed=seed, n_steps=n_steps, dt=dt)
    row["job_id"] = int(job_id)
    return row

# -----------------------
# Main
# -----------------------

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n_points", type=int, default=2000, help="number of parameter points")
    ap.add_argument("--seeds_per_point", type=int, default=4, help="seeds per parameter point")
    ap.add_argument("--seed0", type=int, default=42, help="master seed for scan generator")
    ap.add_argument("--n_steps", type=int, default=1000)
    ap.add_argument("--dt", type=float, default=0.05)
    ap.add_argument("--workers", type=int, default=0, help="0 = auto")
    ap.add_argument("--out", type=str, default="outputs/wide_scan_triocta.csv")
    ap.add_argument("--chunk", type=int, default=64, help="write results in chunks")
    ap.add_argument("--chunksize", type=int, default=1, help="pool imap chunk size")
    args = ap.parse_args()

    rng = np.random.default_rng(args.seed0)
    pts = [sample_params(rng) for _ in range(args.n_points)]

    jobs: List[Tuple[int, Dict[str, Any], int, int, float]] = []
    job_id = 0
    for i, p in enumerate(pts):
        # deterministic seed schedule per point
        base_seed = int(args.seed0 + 100000 * i)
        for j in range(args.seeds_per_point):
            job_id += 1
            jobs.append((job_id, p, base_seed + j, int(args.n_steps), float(args.dt)))

    workers = args.workers if args.workers and args.workers > 0 else (os.cpu_count() or 4)

    print(f"[wide_scan] points={args.n_points}, seeds/pt={args.seeds_per_point}, jobs={len(jobs)}")
    print(f"[wide_scan] workers={workers}, n_steps={args.n_steps}, dt={args.dt}")
    print(f"[wide_scan] out={args.out}")

    ctx = mp.get_context("spawn")  # Windows-safe

    rows_buf: List[Dict[str, Any]] = []
    with ctx.Pool(processes=workers) as pool:
        for idx, row in enumerate(pool.imap_unordered(_task, jobs, chunksize=args.chunksize), start=1):
            rows_buf.append(row)
            if len(rows_buf) >= args.chunk:
                write_rows(args.out, rows_buf)
                rows_buf.clear()
            if idx % 500 == 0:
                print(f"[wide_scan] completed {idx}/{len(jobs)}")

    if rows_buf:
        write_rows(args.out, rows_buf)

    print("[wide_scan] done.")

if __name__ == "__main__":
    main()
