"""
explore_sweep.py
Single-file exploration + parameter sweep sanity reporting.

Usage examples:

1) Quick sweep around your stable-core region
python explore_sweep.py --seeds 2158500047 --steps 2000 --dt 0.03 \
  --eps 0.0002 0.0005 0.001 \
  --g 0.2 0.4 0.8 \
  --k3 0.05 0.1 0.2 \
  --out sweep.csv

2) Random sampling (Latin-ish) with ranges
python explore_sweep.py --seeds 2158500047 2158500045 --steps 2000 --dt 0.03 \
  --eps_range 1e-4 5e-3 --g_range 0.1 3.0 --k3_range 0.05 2.0 \
  --n_random 60 --out sweep.csv

Notes:
- Requires your repo modules: model_core, definitions.
- Does not modify model math; only runs and reports.
"""

from __future__ import annotations

import argparse
import csv
import math
import time
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from definitions import compute_jeff_series

EPS = 1e-12

# -----------------------
# Init (match golden init)
# -----------------------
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

    # If your model_core.run() supports _meta injection (seed/version), pass it.
    try:
        hist = model.run(state, n_steps=int(steps), dt=float(dt), seed=int(seed), version="3.7")
    except TypeError:
        hist = model.run(state, n_steps=int(steps), dt=float(dt))
    return hist


# -----------------------
# Metrics + helpers
# -----------------------
def _finite_frac(x: np.ndarray) -> float:
    x = np.asarray(x)
    if x.size == 0:
        return 0.0
    return float(np.mean(np.isfinite(x)))


def _safe_stats_1d(x: np.ndarray) -> Dict[str, float]:
    """median/p95/max on finite values; NaN if nothing finite."""
    x = np.asarray(x)
    m = np.isfinite(x)
    if not np.any(m):
        return {"med": float("nan"), "p95": float("nan"), "max": float("nan")}
    xf = x[m].astype(float)
    return {
        "med": float(np.median(xf)),
        "p95": float(np.percentile(xf, 95)),
        "max": float(np.max(xf)),
    }


def _znorm(hist: Dict[str, Any], key: str) -> np.ndarray:
    if key not in hist:
        return np.array([], dtype=float)
    Z = np.asarray(hist[key], dtype=float)
    if Z.ndim != 2 or Z.shape[1] != 3:
        # return a shape-compatible NaN vector if time dimension exists
        n = int(Z.shape[0]) if (Z.ndim >= 1) else 0
        return np.full((n,), np.nan, dtype=float)
    return np.linalg.norm(Z, axis=1)


def first_commit_time(J: np.ndarray, t: np.ndarray, thr: float = 1e-6, hold: int = 50) -> Tuple[Optional[float], int]:
    """
    First time where |J|>thr and stays >thr for hold steps.
    Returns (t_commit, sign) or (None, 0).
    """
    J = np.asarray(J, dtype=float)
    t = np.asarray(t, dtype=float)
    if J.size < hold + 1 or t.size != J.size:
        return None, 0
    Jabs = np.abs(J)
    n = len(Jabs)
    for i in range(0, max(0, n - hold)):
        if np.all(Jabs[i : i + hold] > thr):
            s = int(np.sign(np.nanmedian(J[i : i + hold])))
            return float(t[i]), s
    return None, 0


def turning_angle_p95(Z: np.ndarray) -> float:
    """
    Sharpness proxy: p95 of turning angle on unit-direction changes.
    Uses arccos(u_i * u_{i+1}) with masking near zero norm.
    """
    Z = np.asarray(Z, dtype=float)
    if Z.ndim != 2 or Z.shape[1] != 3 or Z.shape[0] < 3:
        return float("nan")

    n = np.linalg.norm(Z, axis=1)
    good = np.isfinite(n) & (n > 1e-12)
    U = np.full_like(Z, np.nan, dtype=float)
    U[good] = Z[good] / n[good, None]

    good_pairs = good[:-1] & good[1:]
    if not np.any(good_pairs):
        return float("nan")

    dots = np.sum(U[:-1][good_pairs] * U[1:][good_pairs], axis=1)
    dots = np.clip(dots, -1.0, 1.0)
    ang = np.arccos(dots)
    ang = ang[np.isfinite(ang)]
    if ang.size == 0:
        return float("nan")
    return float(np.percentile(ang, 95))


def corridor_entropy(phi_index: np.ndarray, n_corridors: int = 12) -> float:
    """Normalized entropy in [0,1]. 1 ~ uniform, 0 ~ single corridor."""
    phi = np.asarray(phi_index)
    if phi.size == 0:
        return float("nan")
    counts = np.bincount((phi.astype(int) % n_corridors), minlength=n_corridors).astype(float)
    p = counts / (np.sum(counts) + EPS)
    p = p[p > 0]
    H = -np.sum(p * np.log(p))
    Hmax = math.log(n_corridors)
    return float(H / (Hmax + EPS))


def first_nonfinite_step(x: np.ndarray) -> int:
    x = np.asarray(x)
    if x.size == 0:
        return -1
    bad = np.where(~np.isfinite(x))[0]
    return int(bad[0]) if bad.size else -1


def classify_regime(m: Dict[str, Any]) -> str:
    # If mostly non-finite anywhere, call it nan_boundary
    if (m.get("finite_frac_Omega", 0.0) < 0.90) or (m.get("finite_frac_kappa", 0.0) < 0.90) or (m.get("finite_frac_J", 0.0) < 0.90):
        return "nan_boundary"

    # Hard boundary if magnitudes explode but still finite-ish
    if np.isfinite(m.get("Omega_max", float("nan"))) and m["Omega_max"] > 1e6:
        return "boundary"
    if np.isfinite(m.get("kappa_max", float("nan"))) and m["kappa_max"] > 1e6:
        return "boundary"
    if np.isfinite(m.get("Ztotal_max", float("nan"))) and m["Ztotal_max"] > 1e6:
        return "boundary"

    # If no commit, label separately
    Jt = m.get("J_commit_t", None)
    if (Jt is None) or (isinstance(Jt, float) and not np.isfinite(Jt)) or (isinstance(Jt, (int, float)) and Jt < 0):
        return "no_commit"

    # Stable: commits + bounded
    if (
        np.isfinite(m.get("Omega_p95", float("nan"))) and m["Omega_p95"] < 1.0 and
        np.isfinite(m.get("kappa_p95", float("nan"))) and m["kappa_p95"] < 1.0 and
        np.isfinite(m.get("Ztotal_p95", float("nan"))) and m["Ztotal_p95"] < 0.1
    ):
        return "stable"

    # Oscillatory: commits, bounded, but strong envelope breathing + geometry activity
    Omega_env_ratio = m.get("Omega_env_ratio", float("nan"))
    turn_p95 = m.get("turn_p95_Ztotal", float("nan"))
    Hcorr = m.get("corr_entropy", float("nan"))

    if (np.isfinite(Omega_env_ratio) and Omega_env_ratio > 1.8 and
        np.isfinite(turn_p95) and turn_p95 > 1.2 and
        np.isfinite(Hcorr) and Hcorr > 0.6):
        return "oscillatory"

    # Default: committed but not clearly stable or oscillatory
    return "committed"


def compute_metrics(hist: Dict[str, Any], *, n_corridors: int = 12) -> Dict[str, Any]:
    t = np.asarray(hist.get("t", []), dtype=float)
    Om = np.asarray(hist.get("Omega", []), dtype=np.complex128)
    kappa = np.asarray(hist.get("kappa", []), dtype=float)
    phi = np.asarray(hist.get("phi_index", []), dtype=int)

    # Jeff early (needed for first_bad_J, commit)
    J = np.asarray(compute_jeff_series(hist), dtype=float)
    J_commit_t, J_commit_sign = first_commit_time(J, t, thr=1e-6, hold=50)

    # metrics dict (MUST exist before writing)
    out: Dict[str, Any] = {}

    # First non-finite indices
    out["first_bad_kappa"] = first_nonfinite_step(kappa)
    out["first_bad_J"] = first_nonfinite_step(J)

    if Om.size and Om.ndim == 2 and Om.shape[1] == 3:
        Om_finite = np.all(np.isfinite(Om.real) & np.isfinite(Om.imag), axis=1)
        bad = np.where(~Om_finite)[0]
        out["first_bad_Omega"] = int(bad[0]) if bad.size else -1
    else:
        out["first_bad_Omega"] = -1

    # Omega stats (safe under NaN rows)
    if Om.size and Om.ndim == 2 and Om.shape[1] == 3:
        absOm = np.abs(Om)
        amp_max = np.full(absOm.shape[0], np.nan, dtype=float)
        good_rows = np.any(np.isfinite(absOm), axis=1)
        if np.any(good_rows):
            amp_max[good_rows] = np.nanmax(absOm[good_rows], axis=1)
        Om_max = float(np.nanmax(amp_max)) if np.any(np.isfinite(amp_max)) else float("nan")
    else:
        amp_max = np.array([], dtype=float)
        Om_max = float("nan")

    # Optional growth proxy (tail slope of log||Omega||)
    if Om.size and Om.ndim == 2 and t.size == Om.shape[0]:
        amp = np.linalg.norm(Om, axis=1)
        good = np.isfinite(amp) & (amp > 0) & np.isfinite(t)
        if np.sum(good) > 10:
            loga = np.log(amp[good])
            tgood = t[good]
            m = max(5, int(0.1 * len(loga)))
            try:
                coeff = np.polyfit(tgood[-m:], loga[-m:], 1)
                out["Omega_growth_rate"] = float(coeff[0])
            except Exception:
                out["Omega_growth_rate"] = float("nan")
        else:
            out["Omega_growth_rate"] = float("nan")
    else:
        out["Omega_growth_rate"] = float("nan")

    # Z norms
    Zt = _znorm(hist, "Z_total")
    Zm = _znorm(hist, "Z_macro")
    Zc = _znorm(hist, "Z_chiral")

    # Finite fractions
    # (Omega proxy: real-part finite fraction is enough to flag NaN cascades)
    out["finite_frac_Omega"] = _finite_frac(Om.real)
    out["finite_frac_kappa"] = _finite_frac(kappa)
    out["finite_frac_J"] = _finite_frac(J)

    # Summary stats
    ks = _safe_stats_1d(kappa)
    out["kappa_med"], out["kappa_p95"], out["kappa_max"] = ks["med"], ks["p95"], ks["max"]

    os = _safe_stats_1d(amp_max)
    out["Omega_med"], out["Omega_p95"], out["Omega_max"] = os["med"], os["p95"], Om_max

    # Envelope ratio proxy
    if np.isfinite(out["Omega_p95"]) and np.isfinite(out["Omega_med"]) and out["Omega_med"] > 0:
        out["Omega_env_ratio"] = float(out["Omega_p95"] / (out["Omega_med"] + EPS))
    else:
        out["Omega_env_ratio"] = float("nan")

    js = _safe_stats_1d(np.abs(J))
    out["Jabs_med"], out["Jabs_p95"], out["Jabs_max"] = js["med"], js["p95"], js["max"]

    zts = _safe_stats_1d(Zt)
    out["Ztotal_med"], out["Ztotal_p95"], out["Ztotal_max"] = zts["med"], zts["p95"], zts["max"]

    zms = _safe_stats_1d(Zm)
    out["Zmacro_med"], out["Zmacro_p95"], out["Zmacro_max"] = zms["med"], zms["p95"], zms["max"]

    zcs = _safe_stats_1d(Zc)
    out["Zchiral_med"], out["Zchiral_p95"], out["Zchiral_max"] = zcs["med"], zcs["p95"], zcs["max"]

    # Commit + corridor metrics
    out["J_commit_t"] = J_commit_t
    out["J_commit_sign"] = int(J_commit_sign)

    out["corr_entropy"] = corridor_entropy(phi, n_corridors=n_corridors)

    if "Z_total" in hist:
        out["turn_p95_Ztotal"] = turning_angle_p95(np.asarray(hist["Z_total"], dtype=float))
    else:
        out["turn_p95_Ztotal"] = float("nan")

    # Meta passthrough
    meta = hist.get("_meta", None)
    out["run_id"] = meta.get("run_id") if isinstance(meta, dict) else None
    out["timestamp_utc"] = meta.get("timestamp_utc") if isinstance(meta, dict) else None

    return out


# -----------------------
# Sweep generation
# -----------------------
def parse_list_or_none(vals: Optional[List[float]]) -> Optional[List[float]]:
    if vals is None or len(vals) == 0:
        return None
    return [float(v) for v in vals]


def random_samples(rng: np.random.Generator, lo: float, hi: float, n: int, log: bool = True) -> np.ndarray:
    lo = float(lo)
    hi = float(hi)
    if log:
        return np.exp(rng.uniform(np.log(lo), np.log(hi), size=n))
    return rng.uniform(lo, hi, size=n)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=int, nargs="+", required=True)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--dt", type=float, default=0.03)
    ap.add_argument("--n_corridors", type=int, default=12)

    ap.add_argument("--eps", type=float, nargs="*")
    ap.add_argument("--g", type=float, nargs="*")
    ap.add_argument("--k3", type=float, nargs="*")

    ap.add_argument("--eps_range", type=float, nargs=2, metavar=("LO", "HI"))
    ap.add_argument("--g_range", type=float, nargs=2, metavar=("LO", "HI"))
    ap.add_argument("--k3_range", type=float, nargs=2, metavar=("LO", "HI"))
    ap.add_argument("--n_random", type=int, default=0)
    ap.add_argument("--rand_seed", type=int, default=12345)

    ap.add_argument("--out", type=str, default="")
    args = ap.parse_args()

    eps_list = parse_list_or_none(args.eps)
    g_list = parse_list_or_none(args.g)
    k3_list = parse_list_or_none(args.k3)

    combos: List[Tuple[float, float, float]] = []

    if eps_list and g_list and k3_list:
        for e in eps_list:
            for gg in g_list:
                for k in k3_list:
                    combos.append((e, gg, k))

    if args.n_random and args.eps_range and args.g_range and args.k3_range:
        rng = np.random.default_rng(int(args.rand_seed))
        Es = random_samples(rng, args.eps_range[0], args.eps_range[1], args.n_random, log=True)
        Gs = random_samples(rng, args.g_range[0], args.g_range[1], args.n_random, log=True)
        Ks = random_samples(rng, args.k3_range[0], args.k3_range[1], args.n_random, log=True)
        combos.extend(list(zip(Es.tolist(), Gs.tolist(), Ks.tolist())))

    if not combos:
        raise SystemExit("No sweep points defined. Provide --eps/--g/--k3 lists or --*_range with --n_random.")

    rows: List[Dict[str, Any]] = []
    regime_counts: Dict[str, int] = {}

    t0 = time.time()
    total = len(args.seeds) * len(combos)
    idx = 0

    for seed in args.seeds:
        for (eps, g, k3) in combos:
            idx += 1
            hist = run_once(seed, args.steps, args.dt, eps, g, k3)
            m = compute_metrics(hist, n_corridors=args.n_corridors)
            regime = classify_regime(m)
            regime_counts[regime] = regime_counts.get(regime, 0) + 1

            row = {
                "seed": int(seed),
                "steps": int(args.steps),
                "dt": float(args.dt),
                "eps": float(eps),
                "g": float(g),
                "k3_scale": float(k3),
                "regime": regime,
                **m,
            }
            rows.append(row)

            if idx % 10 == 0 or idx == total:
                elapsed = time.time() - t0
                print(f"[sweep] {idx}/{total}  regimes={regime_counts}  elapsed={elapsed:.1f}s")

    # Write CSV if requested
    if args.out:
        fieldnames = [
            "seed", "steps", "dt", "eps", "g", "k3_scale", "regime",
            "finite_frac_Omega", "finite_frac_kappa", "finite_frac_J",
            "first_bad_Omega", "first_bad_kappa", "first_bad_J",
            "Omega_med", "Omega_p95", "Omega_max",
            "Omega_growth_rate", "Omega_env_ratio",
            "kappa_med", "kappa_p95", "kappa_max",
            "Jabs_med", "Jabs_p95", "Jabs_max",
            "J_commit_t", "J_commit_sign",
            "Ztotal_med", "Ztotal_p95", "Ztotal_max",
            "Zmacro_med", "Zmacro_p95", "Zmacro_max",
            "Zchiral_med", "Zchiral_p95", "Zchiral_max",
            "corr_entropy", "turn_p95_Ztotal",
            "run_id", "timestamp_utc",
        ]
        with open(args.out, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
            w.writeheader()

            for r in rows:
                # keep schema stable even if future metrics are missing
                r.setdefault("Omega_growth_rate", float("nan"))
                r.setdefault("Omega_env_ratio", float("nan"))
                r.setdefault("first_bad_Omega", -1)
                r.setdefault("first_bad_kappa", -1)
                r.setdefault("first_bad_J", -1)
                w.writerow(r)

        print(f"[sweep] wrote {len(rows)} rows -> {args.out}")

    # Final summary
    print("\n=== Sweep Summary ===")
    print(f"total_runs={len(rows)}")
    for k, v in sorted(regime_counts.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"{k:12s}: {v}")

    # Show a few boundary examples (most informative)
    boundary = [r for r in rows if r.get("regime") in ("boundary", "nan_boundary")]
    if boundary:
        def _sort_key(r: Dict[str, Any]) -> float:
            om = r.get("Omega_max", float("nan"))
            return float(om) if np.isfinite(om) else -1.0

        boundary = sorted(boundary, key=lambda r: (r["regime"], -_sort_key(r)))[:5]
        print("\nTop boundary examples:")
        for r in boundary:
            print(
                f"  seed={r['seed']} eps={r['eps']:.3g} g={r['g']:.3g} k3={r['k3_scale']:.3g} "
                f"regime={r['regime']} Omega_max={r.get('Omega_max', float('nan')):.3g} "
                f"Zt_max={r.get('Ztotal_max', float('nan')):.3g} "
                f"first_bad(O,k,J)=({r.get('first_bad_Omega', -1)},{r.get('first_bad_kappa', -1)},{r.get('first_bad_J', -1)})"
            )


if __name__ == "__main__":
    main()
