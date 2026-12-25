# edge_map.py
# Purpose: map g_crit (boundary) per (seed, eps, k3, dt) using bracket + binary search
# and log both "failure timing" + "geometric activity" (v_rec) on finite segments.

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from definitions import compute_jeff_series, compute_recursive_velocity_geom


# ---------------------------
# Init + run wrapper (yours)
# ---------------------------

def make_initial_state(seed: int) -> ModelState:
    rng = np.random.default_rng(int(seed))
    phases = rng.uniform(0.0, 2.0 * np.pi, size=3)
    amps = rng.uniform(0.05, 0.15, size=3)
    Omega0 = amps * np.exp(1j * phases)

    return ModelState(
        Omega=Omega0.astype(complex),
        phi_index=0,
        cycle_stage=0,
        identity_state=0,
        z=0.0,
        t=0.0,
        step=0,
    )

def run_once(seed: int, steps: int, dt: float, eps: float, g: float, k3: float) -> Dict[str, Any]:
    k_vals = np.array([1.0, 1.0, float(k3)], dtype=float)
    params = ModelParams(eps=float(eps), g=float(g), k_vals=k_vals)
    model = TriOctaPhaseLockModel(params)
    state = make_initial_state(seed)

    # Optional metadata injection if supported
    try:
        hist = model.run(state, n_steps=int(steps), dt=float(dt), seed=int(seed), version="3.7")
    except TypeError:
        hist = model.run(state, n_steps=int(steps), dt=float(dt))
    return hist


# ---------------------------
# Utilities
# ---------------------------

def _finite_mask_complex2d(O: np.ndarray) -> np.ndarray:
    # O shape (n,3) complex
    return np.all(np.isfinite(O.real) & np.isfinite(O.imag), axis=1)

def _finite_mask_float1d(x: np.ndarray) -> np.ndarray:
    return np.isfinite(x)

def first_nonfinite_step(x: np.ndarray) -> int:
    """Return first index where x is non-finite; -1 if all finite."""
    m = np.isfinite(x)
    bad = np.where(~m)[0]
    return int(bad[0]) if bad.size else -1

def first_nonfinite_step_Omega(Om: np.ndarray) -> int:
    m = _finite_mask_complex2d(Om) if (Om.ndim == 2 and Om.shape[1] == 3) else np.array([], dtype=bool)
    if m.size == 0:
        return -1
    bad = np.where(~m)[0]
    return int(bad[0]) if bad.size else -1

def min_positive(*vals: int) -> int:
    vv = [v for v in vals if isinstance(v, (int, np.integer)) and v >= 0]
    return int(min(vv)) if vv else -1

def slice_finite_prefix(mask: np.ndarray) -> int:
    """
    Return length of the longest prefix of True values.
    If mask[0] is False, returns 0.
    """
    if mask.size == 0:
        return 0
    # first False index
    bad = np.where(~mask)[0]
    return int(bad[0]) if bad.size else int(mask.size)

def safe_stats(x: np.ndarray) -> Dict[str, float]:
    x = np.asarray(x, dtype=float)
    x = x[np.isfinite(x)]
    if x.size == 0:
        return {"mean": float("nan"), "p95": float("nan"), "max": float("nan")}
    return {"mean": float(np.mean(x)), "p95": float(np.percentile(x, 95)), "max": float(np.max(x))}


# ---------------------------
# Core metrics (incl. v_rec)
# ---------------------------

def compute_metrics(hist: Dict[str, Any], *, z_key: str = "Z_total") -> Dict[str, Any]:
    t = np.asarray(hist.get("t", []), dtype=float)
    Om = np.asarray(hist.get("Omega", []), dtype=np.complex128)
    kappa = np.asarray(hist.get("kappa", []), dtype=float)

    # Jeff series (float, may contain nan)
    J = np.asarray(compute_jeff_series(hist), dtype=float)

    # finite fractions
    Om_f = _finite_mask_complex2d(Om) if (Om.ndim == 2 and Om.shape[1] == 3) else np.array([], dtype=bool)
    k_f = np.isfinite(kappa)
    j_f = np.isfinite(J)

    out: Dict[str, Any] = {}
    out["finite_frac_Omega"] = float(np.mean(Om_f)) if Om_f.size else 0.0
    out["finite_frac_kappa"] = float(np.mean(k_f)) if k_f.size else 0.0
    out["finite_frac_J"] = float(np.mean(j_f)) if j_f.size else 0.0

    # first non-finite
    out["first_bad_Omega"] = first_nonfinite_step_Omega(Om)
    out["first_bad_kappa"] = first_nonfinite_step(kappa)
    out["first_bad_J"] = first_nonfinite_step(J)

    first_bad_any = min_positive(out["first_bad_Omega"], out["first_bad_kappa"], out["first_bad_J"])
    out["first_bad_any"] = first_bad_any

    if first_bad_any >= 0 and t.ndim == 1 and t.size > first_bad_any:
        out["t_first_bad"] = float(t[first_bad_any])
    else:
        out["t_first_bad"] = float("nan")

    # v_rec on finite prefix only (prevents one NaN later from poisoning stats)
    # define prefix where Omega+kappa+J are all finite
    if t.size >= 2:
        good_step = np.ones(t.size, dtype=bool)
        if Om_f.size == t.size:
            good_step &= Om_f
        if k_f.size == t.size:
            good_step &= k_f
        if j_f.size == t.size:
            good_step &= j_f
        L = slice_finite_prefix(good_step)
    else:
        L = 0

    out["finite_prefix_len"] = int(L)

    if L >= 2:
        hist_prefix = dict(hist)
        # slice time series keys we know are per-step
        for key in ["t", "kappa", "z", "phi_index", "Omega", "Z_total", "Z_macro", "Z_chiral"]:
            if key in hist_prefix:
                arr = np.asarray(hist_prefix[key])
                hist_prefix[key] = arr[:L].copy()

        try:
            v = compute_recursive_velocity_geom(hist_prefix, z_key=z_key, w_kappa=0.0)
            vstats = safe_stats(v)
            out["vrec_mean"] = vstats["mean"]
            out["vrec_p95"] = vstats["p95"]
            out["vrec_max"] = vstats["max"]
        except Exception:
            out["vrec_mean"] = float("nan")
            out["vrec_p95"] = float("nan")
            out["vrec_max"] = float("nan")
    else:
        out["vrec_mean"] = float("nan")
        out["vrec_p95"] = float("nan")
        out["vrec_max"] = float("nan")

    # quick magnitude summaries (finite only)
    if Om.ndim == 2 and Om.shape[1] == 3 and Om.size:
        absOm = np.abs(Om)
        amp_max = np.nanmax(absOm, axis=1)
        out.update({f"Omega_{k}": v for k, v in safe_stats(amp_max).items()})
    else:
        out["Omega_mean"] = out["Omega_p95"] = out["Omega_max"] = float("nan")

    out.update({f"kappa_{k}": v for k, v in safe_stats(kappa).items()})
    out.update({f"Jabs_{k}": v for k, v in safe_stats(np.abs(J)).items()})

    # meta passthrough (if present)
    meta = hist.get("_meta")
    out["run_id"] = meta.get("run_id") if isinstance(meta, dict) else None
    out["timestamp_utc"] = meta.get("timestamp_utc") if isinstance(meta, dict) else None

    return out


# ---------------------------
# Regime classification
# ---------------------------

def classify_regime(m: Dict[str, Any]) -> str:
    # non-finite -> nan_boundary
    if (m["finite_frac_Omega"] < 0.90) or (m["finite_frac_kappa"] < 0.90) or (m["finite_frac_J"] < 0.90):
        return "nan_boundary"

    # magnitude blow-up but still finite
    if np.isfinite(m.get("Omega_max", np.nan)) and m["Omega_max"] > 1e6:
        return "boundary"
    if np.isfinite(m.get("kappa_max", np.nan)) and m["kappa_max"] > 1e6:
        return "boundary"

    # otherwise: committed-ish bucket
    return "finite"


# ---------------------------
# Edge finder (binary search)
# ---------------------------

def find_gcrit_for_seed(
    *,
    seed: int,
    eps: float,
    k3: float,
    dt: float,
    steps: int,
    g_lo: float,
    g_hi: float,
    tol: float,
    iters: int,
    fail_set: set[str],
    z_key: str,
) -> Dict[str, Any]:

    def run_g(g: float) -> Tuple[Dict[str, Any], str]:
        hist = run_once(seed=seed, steps=steps, dt=dt, eps=eps, g=g, k3=k3)
        m = compute_metrics(hist, z_key=z_key)
        m["regime"] = classify_regime(m)
        # attach params
        m.update(dict(seed=int(seed), eps=float(eps), g=float(g), k3_scale=float(k3), dt=float(dt), steps=int(steps)))
        return m, m["regime"]

    m_lo, r_lo = run_g(g_lo)
    m_hi, r_hi = run_g(g_hi)

    def is_fail(reg: str) -> bool:
        return reg in fail_set

    out: Dict[str, Any] = {}
    out.update(dict(seed=int(seed), eps=float(eps), k3_scale=float(k3), dt=float(dt), steps=int(steps),
                    g_lo=float(g_lo), g_hi=float(g_hi), tol=float(tol), iters=int(iters),
                    z_key=str(z_key),
                    regime_lo=r_lo, regime_hi=r_hi))

    # require bracket: lo not-fail, hi fail
    if is_fail(r_lo):
        out["status"] = "unbracketed_lo_fails"
        out["gcrit"] = float(g_lo)
        # store the point we actually have
        out.update({f"crit_{k}": v for k, v in m_lo.items()})
        return out

    if not is_fail(r_hi):
        out["status"] = "unbracketed_hi_not_fail"
        out["gcrit"] = float("nan")
        out.update({f"crit_{k}": v for k, v in m_hi.items()})
        return out

    lo, hi = float(g_lo), float(g_hi)
    best_fail = m_hi

    for _ in range(int(iters)):
        if (hi - lo) <= float(tol):
            break
        mid = 0.5 * (lo + hi)
        m_mid, r_mid = run_g(mid)
        if is_fail(r_mid):
            hi = mid
            best_fail = m_mid
        else:
            lo = mid

    out["status"] = "ok"
    out["gcrit"] = float(hi)
    out["g_bracket_width"] = float(hi - lo)
    out.update({f"crit_{k}": v for k, v in best_fail.items()})
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", nargs="+", type=int, required=True)
    ap.add_argument("--eps", nargs="+", type=float, required=True)
    ap.add_argument("--k3", nargs="+", type=float, required=True)
    ap.add_argument("--dt", type=float, required=True)
    ap.add_argument("--steps", type=int, default=2000)

    ap.add_argument("--g_lo", type=float, default=0.64)
    ap.add_argument("--g_hi", type=float, default=0.72)
    ap.add_argument("--tol", type=float, default=0.0005)
    ap.add_argument("--iters", type=int, default=20)

    ap.add_argument("--fail", nargs="+", default=["nan_boundary", "boundary"])
    ap.add_argument("--z_key", default="Z_total")

    ap.add_argument("--out", default="edge_map.csv")
    args = ap.parse_args()

    fail_set = set(args.fail)

    rows: List[Dict[str, Any]] = []
    total = len(args.seeds) * len(args.eps) * len(args.k3)
    done = 0

    for seed in args.seeds:
        for eps in args.eps:
            for k3 in args.k3:
                row = find_gcrit_for_seed(
                    seed=seed, eps=eps, k3=k3, dt=args.dt, steps=args.steps,
                    g_lo=args.g_lo, g_hi=args.g_hi, tol=args.tol, iters=args.iters,
                    fail_set=fail_set, z_key=args.z_key,
                )
                rows.append(row)
                done += 1
                if done % 10 == 0 or done == total:
                    print(f"[edge] {done}/{total} done")

    # stable field list: union of keys
    keys = sorted({k for r in rows for k in r.keys()})
    with open(args.out, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)

    print(f"[edge] wrote {len(rows)} rows -> {args.out}")


if __name__ == "__main__":
    main()
