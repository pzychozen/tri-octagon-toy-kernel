#!/usr/bin/env python3
"""Dual-backend delta-scan for the three-way reciprocal rational map construct.

Family:
    f_{A,B}(x) = (A x^4 - B x^2 + 1) / (x^4 - B x^2 + A)

We compare (default 'b_only' mode):
    special: (A,B) = (pi, e)
    control: (A,B) = (pi, e + delta)

In 'antisym' mode we instead use:
    special: (A,B) = (pi, e)
    control: (A,B) = (pi + delta, e - delta)

Metrics (computed at lock points):
- Lock conditions: f(x)=+1 and f(x)=-1.
- Stiffness:  S = |f'(x*)|  (reported as logS = log(S + eps_s)).
- Drift:      d = ||x*| - 1|.

Numerical strategy:
- For f(x)=+1, the lock points are exactly x = +/-1 for A != 1. We do NOT root-find.
- For f(x)=-1, the lock equation reduces to a quadratic in y=x^2:
      (A+1) y^2 - 2 B y + (A+1) = 0
  We solve this quadratic and take x = +/- sqrt(y). This is stable and works with
  arbitrary precision (mpmath) for extremely small deltas (e.g. 1e-1000).

Outputs (Phase–FM style):
- <prefix>_per_rep.csv : replicate-level rows across all deltas
- <prefix>_summary.csv : per-delta means + 95% CI for each metric/branch/side
- <prefix>_contrasts.csv : per-delta paired differences (special-control) + 95% CI

Notes:
- float64 cannot represent deltas < ~1e-324 (underflows to 0). For those (and for
  safety far above that), use --backend auto (default), which switches to mpmath
  when delta < --float-threshold.
- If you want pure local sensitivity, set --sigmaB 0 (recommended for tiny deltas).

Example:
  python threeway_dual_scan.py --delta-exp-min 1 --delta-exp-max 12 --R 8192 \
      --sigmaB 0 --backend auto --out-prefix threeway_pi_e_local

Ultra-small:
  python threeway_dual_scan.py --delta-exp-min 50 --delta-exp-max 1000 --R 128 \
      --sigmaB 0 --backend auto --out-prefix threeway_ultra
"""

from __future__ import annotations

import argparse
import csv
import math
import cmath
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Tuple

import numpy as np

try:
    import mpmath as mp  # type: ignore
except Exception:
    mp = None


@dataclass
class MetricRow:
    delta_exp: int
    delta: str
    backend: str
    rep: int
    lock: str     # 'plus' (f=+1) or 'minus' (f=-1)
    side: str     # 'pos' (near +1) or 'neg' (near -1)
    ok: int
    x_special: str
    x_control: str
    logS_special: float
    logS_control: float
    drift_special: float
    drift_control: float
    logS_diff: float
    drift_diff: float

    # High-precision drift strings (mp backend) so ultra-small values aren't lost in float conversion
    drift_special_str: str
    drift_control_str: str
    drift_diff_str: str

    # Detectability diagnostics (per-rep; conservative)
    detect_logS: int
    detect_drift: int

    # Failure reason (when ok=0) or other notes
    reason: str

    # Preserve delta as string (delta itself may underflow in float64 tooling)
    delta_str: str

    # High-precision logS strings (mp backend) to preserve values that would
    # round away when cast to float.
    logS_special_str: str
    logS_control_str: str
    logS_diff_str: str


def mean_ci95(arr: np.ndarray) -> Tuple[float, float, float, int]:
    arr = arr[np.isfinite(arr)]
    n = int(arr.size)
    if n == 0:
        return float('nan'), float('nan'), float('nan'), 0
    m = float(np.mean(arr))
    s = float(np.std(arr, ddof=1)) if n > 1 else 0.0
    se = s / math.sqrt(n) if n > 0 else float('inf')
    z = 1.96
    return m, m - z * se, m + z * se, n


def detectability_float(diff: float, scale: float) -> int:
    """Conservative numeric detectability test in float64.

    Returns 1 if |diff| is safely above floating rounding noise, else 0.
    """
    if not math.isfinite(diff):
        return 0
    # A fairly strict factor to avoid "detecting" pure rounding.
    tol = 50.0 * np.finfo(float).eps * max(1.0, abs(scale))
    return 1 if abs(diff) > tol else 0


def detectability_mp(diff_mp, scale_mp) -> int:
    """Conservative numeric detectability test in mpmath."""
    if diff_mp is None:
        return 0
    # mp.eps is ~2^(-prec). Multiply by a safety factor.
    tol = mp.mpf('50') * mp.eps * max(mp.mpf('1'), abs(scale_mp))
    return 1 if abs(diff_mp) > tol else 0


# ---------------------- float backend helpers ----------------------

def f_and_deriv_float(x: complex, A: float, B: float) -> Tuple[complex, complex]:
    # Works for both real and complex x.
    x2 = x * x
    x3 = x2 * x
    x4 = x2 * x2
    N = A * x4 - B * x2 + 1.0
    D = x4 - B * x2 + A
    Np = 4.0 * A * x3 - 2.0 * B * x
    Dp = 4.0 * x3 - 2.0 * B * x
    f = N / D
    fp = (Np * D - N * Dp) / (D * D)
    return f, fp


def solve_minus_roots_float(A: float, B: float, allow_complex: bool) -> List[complex]:
    """Solve (A+1)y^2 - 2By + (A+1)=0 for y=x^2, return x roots.

    If allow_complex is False, only real roots are returned.
    If allow_complex is True, complex roots are returned when the discriminant is negative.
    """
    a = A + 1.0
    b = -2.0 * B
    c = A + 1.0
    disc = b * b - 4.0 * a * c
    if disc < 0.0:
        if not allow_complex:
            return []
        sqrt_disc = 1j * math.sqrt(-disc)
    else:
        sqrt_disc = math.sqrt(disc)

    y1 = (-b + sqrt_disc) / (2.0 * a)
    y2 = (-b - sqrt_disc) / (2.0 * a)
    xs: List[complex] = []
    for y in (y1, y2):
        # For real-only mode, require y>0 real.
        if not allow_complex:
            if isinstance(y, complex) or (y <= 0.0) or (not math.isfinite(y)):
                continue
            r = math.sqrt(y)
            xs.extend([r, -r])
        else:
            # Complex mode: take principal sqrt.
            r = cmath.sqrt(y)
            xs.extend([r, -r])
    return xs


def pick_near(xs: List[complex], target: float) -> Optional[complex]:
    if not xs:
        return None
    return min(xs, key=lambda v: abs(v - target))


def metrics_at_x_float(x: complex, A: float, B: float, eps_s: float) -> Tuple[float, float]:
    _, fp = f_and_deriv_float(x, A, B)
    logS = math.log(abs(fp) + eps_s)
    drift = abs(abs(x) - 1.0)
    return logS, drift


# ---------------------- mp backend helpers ----------------------

def mp_set_dps_for_delta(delta_exp: int, extra: int) -> None:
    # Need enough digits to resolve 10^-delta_exp plus safety.
    # extra default ~ 50.
    mp.mp.dps = max(80, delta_exp + extra)


def f_and_deriv_mp(x, A, B):
    x2 = x * x
    x3 = x2 * x
    x4 = x2 * x2
    N = A * x4 - B * x2 + mp.mpf('1')
    D = x4 - B * x2 + A
    Np = mp.mpf('4') * A * x3 - mp.mpf('2') * B * x
    Dp = mp.mpf('4') * x3 - mp.mpf('2') * B * x
    f = N / D
    fp = (Np * D - N * Dp) / (D * D)
    return f, fp


def solve_minus_roots_mp(A, B, allow_complex: bool) -> List:
    a = A + mp.mpf('1')
    b = -mp.mpf('2') * B
    c = A + mp.mpf('1')
    disc = b * b - mp.mpf('4') * a * c
    if disc < 0 and not allow_complex:
        return []
    # mp.sqrt handles negative discriminant by returning an imaginary value.
    sqrt_disc = mp.sqrt(disc)
    y1 = (-b + sqrt_disc) / (mp.mpf('2') * a)
    y2 = (-b - sqrt_disc) / (mp.mpf('2') * a)
    xs = []
    for y in (y1, y2):
        if not allow_complex:
            if y > 0:
                r = mp.sqrt(y)
                xs.extend([r, -r])
        else:
            # Complex mode: take principal sqrt.
            r = mp.sqrt(y)
            xs.extend([r, -r])
    return xs


def pick_near_mp(xs: List, target: float):
    if not xs:
        return None
    t = mp.mpf(str(target))
    return min(xs, key=lambda v: abs(v - t))


def metrics_at_x_mp_raw(x, A, B, eps_s: float):
    _, fp = f_and_deriv_mp(x, A, B)
    logS_mp = mp.log(abs(fp) + mp.mpf(str(eps_s)))
    drift_mp = abs(abs(x) - mp.mpf('1'))
    return logS_mp, drift_mp


def metrics_at_x_mp(x, A, B, eps_s: float) -> Tuple[float, float]:
    logS_mp, drift_mp = metrics_at_x_mp_raw(x, A, B, eps_s)
    # NOTE: for ultra-small deltas, drift may be < 1e-308 and would become 0.0
    # as a float; we preserve exact drift in string columns and use mp values
    # for detectability tests.
    logS = float(logS_mp)
    drift = float(drift_mp) if abs(drift_mp) >= mp.mpf('1e-308') else 0.0
    return logS, drift


def mp_to_str(x) -> str:
    # compact scientific string
    return mp.nstr(x, 30)


# ---------------------- main experiment ----------------------

def run_scan(
    R: int,
    delta_exp_min: int,
    delta_exp_max: int,
    delta_mode: str,
    sigmaA: float,
    sigmaB: float,
    seed: int,
    backend: str,
    float_threshold: float,
    mp_extra_dps: int,
    eps_s: float,
    out_prefix: str,
    allow_complex_locks: bool,
    trust_detect: float,
    trust_require_ci: bool,
) -> None:
    rng = np.random.default_rng(seed)

    A0_f = math.pi
    B0_f = math.e

    per_rep_rows: List[Dict] = []
    summary_rows: List[Dict] = []
    contrast_rows: List[Dict] = []

    # Pre-sample paired noise for replicates (float). For mp runs we convert these.
    etaA = rng.normal(0.0, sigmaA, size=R)
    etaB = rng.normal(0.0, sigmaB, size=R)

    for kexp in range(delta_exp_min, delta_exp_max + 1):
        # delta = 10^-kexp
        # NOTE: for kexp > ~308 this underflows to 0.0 in float64, but that's
        # fine because auto backend will switch to mpmath.
        delta_f = 10.0 ** (-kexp)

        use_mp = False
        chosen_backend = backend
        if backend == 'auto':
            use_mp = (delta_f < float_threshold)
            chosen_backend = 'mp' if use_mp else 'numpy'
        elif backend == 'mp':
            use_mp = True
        elif backend == 'numpy':
            use_mp = False
        else:
            raise ValueError("backend must be one of: auto, numpy, mp")
        # ---- Debug: report backend transitions once ----
        if kexp == delta_exp_min:
            print(f"[scan] starting at delta_exp={kexp}, backend={chosen_backend}")

        if backend == "auto":
            if kexp > delta_exp_min:
                prev_delta_f = 10.0 ** (-(kexp - 1))
                prev_use_mp = (prev_delta_f < float_threshold)
                if prev_use_mp != use_mp:
                    print(f"[scan] backend switch at delta_exp={kexp} → {chosen_backend}")

        # Prepare constants
        delta_str = f"1e-{kexp}"
        if use_mp:
            if mp is None:
                raise RuntimeError("mpmath not installed, cannot use mp backend")
            mp_set_dps_for_delta(kexp, mp_extra_dps)
            A0 = mp.pi
            B0 = mp.e
            delta = mp.mpf('10') ** (-kexp)
        else:
            A0 = A0_f
            B0 = B0_f
            delta = delta_f
        
        # Accumulators per (lock,side,metric)
        # We'll store arrays of special/control and diffs.
        data: Dict[Tuple[str, str], Dict[str, List[float]]] = {}
        for lock in ('plus', 'minus'):
            for side in ('pos', 'neg'):
                data[(lock, side)] = {
                    'logS_special': [], 'logS_control': [], 'logS_diff': [],
                    'drift_special': [], 'drift_control': [], 'drift_diff': [],
                    'ok': [],
                    'detect_logS': [],
                    'detect_drift': [],
                }

        for r in range(R):
            if use_mp:
                etaA_mp = mp.mpf(str(etaA[r]))
                etaB_mp = mp.mpf(str(etaB[r]))
                # Baseline (special) parameters
                A_special = A0 + etaA_mp
                B_special = B0 + etaB_mp
                if delta_mode == 'b_only':
                    # Original design: perturb B only in the control condition
                    A_control = A_special
                    B_control = (B0 + delta) + etaB_mp
                elif delta_mode == 'antisym':
                    # Asymmetric perturbation: (pi, e) -> (pi + delta, e - delta)
                    A_control = (A0 + delta) + etaA_mp
                    B_control = (B0 - delta) + etaB_mp
                else:
                    raise ValueError(f"unknown delta_mode: {delta_mode}")
            else:
                etaA_f = float(etaA[r])
                etaB_f = float(etaB[r])
                # Baseline (special) parameters
                A_special = float(A0 + etaA_f)
                B_special = float(B0 + etaB_f)
                if delta_mode == 'b_only':
                    # Original design: perturb B only in the control condition
                    A_control = A_special
                    B_control = float((B0 + delta) + etaB_f)
                elif delta_mode == 'antisym':
                    # Asymmetric perturbation: (pi, e) -> (pi + delta, e - delta)
                    A_control = float((A0 + delta) + etaA_f)
                    B_control = float((B0 - delta) + etaB_f)
                else:
                    raise ValueError(f"unknown delta_mode: {delta_mode}")
            
            for lock in ('plus', 'minus'):
                for side, target in (('pos', +1.0), ('neg', -1.0)):
                    ok = True
                    reason = ""
                    drift_sp_str = drift_ct_str = drift_df_str = 'nan'
                    logS_sp_str = logS_ct_str = logS_df_str = 'nan'
                    detect_logS = 0
                    detect_drift = 0

                    if lock == 'plus':
                        # exact lock points +/-1 (for A != 1). Use target directly.
                        x_sp = mp.mpf(str(target)) if use_mp else float(target)
                        x_ct = x_sp

                        # compute stiffness/drift at x = +/-1
                        if use_mp:
                            logS_sp_mp, drift_sp_mp = metrics_at_x_mp_raw(x_sp, A_special, B_special, eps_s)
                            logS_ct_mp, drift_ct_mp = metrics_at_x_mp_raw(x_ct, A_control, B_control, eps_s)
                            logS_sp = float(logS_sp_mp)
                            logS_ct = float(logS_ct_mp)
                            logS_sp_str = mp.nstr(logS_sp_mp, 40)
                            logS_ct_str = mp.nstr(logS_ct_mp, 40)
                            drift_sp = float(drift_sp_mp) if abs(drift_sp_mp) >= mp.mpf('1e-308') else 0.0
                            drift_ct = float(drift_ct_mp) if abs(drift_ct_mp) >= mp.mpf('1e-308') else 0.0
                            x_sp_s = mp_to_str(x_sp)
                            x_ct_s = x_sp_s
                            drift_sp_str = mp.nstr(drift_sp_mp, 40)
                            drift_ct_str = mp.nstr(drift_ct_mp, 40)
                        else:
                            logS_sp, drift_sp = metrics_at_x_float(float(target), A_special, B_special, eps_s)
                            logS_ct, drift_ct = metrics_at_x_float(float(target), A_control, B_control, eps_s)
                            x_sp_s = f"{target:.1f}"
                            x_ct_s = x_sp_s
                            drift_sp_str = f"{drift_sp:.17g}"
                            drift_ct_str = f"{drift_ct:.17g}"
                            logS_sp_str = f"{logS_sp:.17g}"
                            logS_ct_str = f"{logS_ct:.17g}"
                    else:
                        # minus: solve quadratic in y=x^2
                        if use_mp:
                            roots = solve_minus_roots_mp(A_special, B_special, allow_complex_locks)
                            x_sp = pick_near_mp(roots, target)
                            roots2 = solve_minus_roots_mp(A_control, B_control, allow_complex_locks)
                            x_ct = pick_near_mp(roots2, target)
                            if x_sp is None or x_ct is None:
                                ok = False
                                reason = "no_lock_root"
                                logS_sp = logS_ct = drift_sp = drift_ct = float('nan')
                                x_sp_s = x_ct_s = 'nan'
                            else:
                                logS_sp_mp, drift_sp_mp = metrics_at_x_mp_raw(x_sp, A_special, B_special, eps_s)
                                logS_ct_mp, drift_ct_mp = metrics_at_x_mp_raw(x_ct, A_control, B_control, eps_s)
                                logS_sp = float(logS_sp_mp)
                                logS_ct = float(logS_ct_mp)
                                logS_sp_str = mp.nstr(logS_sp_mp, 40)
                                logS_ct_str = mp.nstr(logS_ct_mp, 40)
                                drift_sp = float(drift_sp_mp) if abs(drift_sp_mp) >= mp.mpf('1e-308') else 0.0
                                drift_ct = float(drift_ct_mp) if abs(drift_ct_mp) >= mp.mpf('1e-308') else 0.0
                                x_sp_s = mp_to_str(x_sp)
                                x_ct_s = mp_to_str(x_ct)
                                drift_sp_str = mp.nstr(drift_sp_mp, 40)
                                drift_ct_str = mp.nstr(drift_ct_mp, 40)
                        else:
                            roots = solve_minus_roots_float(A_special, B_special, allow_complex_locks)
                            roots2 = solve_minus_roots_float(A_control, B_control, allow_complex_locks)
                            x_sp = pick_near(roots, target)
                            x_ct = pick_near(roots2, target)
                            if x_sp is None or x_ct is None:
                                ok = False
                                reason = "no_lock_root"
                                logS_sp = logS_ct = drift_sp = drift_ct = float('nan')
                                x_sp_s = x_ct_s = 'nan'
                            else:
                                logS_sp, drift_sp = metrics_at_x_float(x_sp, A_special, B_special, eps_s)
                                logS_ct, drift_ct = metrics_at_x_float(x_ct, A_control, B_control, eps_s)
                                x_sp_s = f"{x_sp.real:.17g}{'+' if isinstance(x_sp, complex) and x_sp.imag >= 0 else ''}{x_sp.imag:.17g}j" if isinstance(x_sp, complex) and x_sp.imag != 0 else f"{x_sp.real:.17g}"
                                x_ct_s = f"{x_ct.real:.17g}{'+' if isinstance(x_ct, complex) and x_ct.imag >= 0 else ''}{x_ct.imag:.17g}j" if isinstance(x_ct, complex) and x_ct.imag != 0 else f"{x_ct.real:.17g}"
                                drift_sp_str = f"{drift_sp:.17g}"
                                drift_ct_str = f"{drift_ct:.17g}"
                                logS_sp_str = f"{logS_sp:.17g}"
                                logS_ct_str = f"{logS_ct:.17g}"

                    logS_diff = (logS_sp - logS_ct) if ok else float('nan')
                    drift_diff = (drift_sp - drift_ct) if ok else float('nan')
                    if ok:
                        drift_df_str = (
                            mp.nstr((drift_sp_mp - drift_ct_mp), 40) if use_mp else f"{drift_diff:.17g}"
                        )
                        logS_df_str = (
                            mp.nstr((logS_sp_mp - logS_ct_mp), 40) if use_mp else f"{logS_diff:.17g}"
                        )
                        drift_sp_str = drift_sp_str if drift_sp_str != 'nan' else (mp.nstr(drift_sp_mp, 40) if use_mp else f"{drift_sp:.17g}")
                        drift_ct_str = drift_ct_str if drift_ct_str != 'nan' else (mp.nstr(drift_ct_mp, 40) if use_mp else f"{drift_ct:.17g}")

                        # Conservative detectability: numeric floor test (doesn't use sampling variability).
                        if use_mp:
                            scale_logS = max(abs(logS_sp_mp), abs(logS_ct_mp), mp.mpf('1'))
                            scale_drift = max(abs(drift_sp_mp), abs(drift_ct_mp), mp.mpf('1'))
                            detect_logS = detectability_mp(logS_sp_mp - logS_ct_mp, scale_logS)
                            detect_drift = detectability_mp(drift_sp_mp - drift_ct_mp, scale_drift)
                        else:
                            scale_logS_f = max(1.0, abs(logS_sp), abs(logS_ct))
                            scale_drift_f = max(1.0, abs(drift_sp), abs(drift_ct))
                            detect_logS = detectability_float(logS_diff, scale_logS_f)
                            detect_drift = detectability_float(drift_diff, scale_drift_f)
                    
                    # store
                    key = (lock, side)
                    data[key]['logS_special'].append(logS_sp)
                    data[key]['logS_control'].append(logS_ct)
                    data[key]['logS_diff'].append(logS_diff)
                    data[key]['drift_special'].append(drift_sp)
                    data[key]['drift_control'].append(drift_ct)
                    data[key]['drift_diff'].append(drift_diff)
                    data[key]['ok'].append(1 if ok else 0)
                    data[key]['detect_logS'].append(detect_logS)
                    data[key]['detect_drift'].append(detect_drift)

                    # per-rep row (optional but useful)
                    per_rep_rows.append(MetricRow(
                        delta_exp=kexp,
                        delta=delta_str,
                        backend=chosen_backend,
                        rep=r,
                        lock=lock,
                        side=side,
                        ok=1 if ok else 0,
                        x_special=x_sp_s,
                        x_control=x_ct_s,
                        logS_special=logS_sp,
                        logS_control=logS_ct,
                        drift_special=drift_sp,
                        drift_control=drift_ct,
                        logS_diff=logS_diff,
                        drift_diff=drift_diff,
                        drift_special_str=drift_sp_str,
                        drift_control_str=drift_ct_str,
                        drift_diff_str=drift_df_str,
                        detect_logS=detect_logS,
                        detect_drift=detect_drift,
                        reason=reason,
                        delta_str=delta_str,
                        logS_special_str=logS_sp_str,
                        logS_control_str=logS_ct_str,
                        logS_diff_str=logS_df_str,
                    ).__dict__)

        # Summaries + contrasts for this delta
        for (lock, side), dct in data.items():
            ok_rate = float(np.mean(np.array(dct['ok'], dtype=float)))

            detect_rate_logS = float(np.mean(np.array(dct['detect_logS'], dtype=float))) if dct['detect_logS'] else float('nan')
            detect_rate_drift = float(np.mean(np.array(dct['detect_drift'], dtype=float))) if dct['detect_drift'] else float('nan')
            
            for metric in ('logS', 'drift'):
                sp = np.array(dct[f'{metric}_special'], dtype=float)
                ct = np.array(dct[f'{metric}_control'], dtype=float)
                df = np.array(dct[f'{metric}_diff'], dtype=float)

                m_sp, lo_sp, hi_sp, n_sp = mean_ci95(sp)
                m_ct, lo_ct, hi_ct, n_ct = mean_ci95(ct)
                m_df, lo_df, hi_df, n_df = mean_ci95(df)

                # Extra diagnostics: standard error + z-score for the paired diff
                df_finite = df[np.isfinite(df)]
                std_df = float(np.std(df_finite, ddof=1)) if df_finite.size > 1 else 0.0
                se_df = std_df / math.sqrt(df_finite.size) if df_finite.size > 0 else float('inf')
                z_df = (m_df / se_df) if (se_df > 0 and math.isfinite(m_df) and math.isfinite(se_df)) else float('nan')
                ci_excludes_zero = int((lo_df > 0.0) or (hi_df < 0.0))

                detect_rate = detect_rate_logS if metric == 'logS' else detect_rate_drift

                summary_rows.append({
                    'delta_exp': kexp,
                    'delta': f"1e-{kexp}",
                    'backend': chosen_backend,
                    'lock': lock,
                    'side': side,
                    'metric': metric,
                    'mean_special': m_sp,
                    'ci_lo_special': lo_sp,
                    'ci_hi_special': hi_sp,
                    'mean_control': m_ct,
                    'ci_lo_control': lo_ct,
                    'ci_hi_control': hi_ct,
                    'ok_rate': ok_rate,
                    'detect_rate': detect_rate,
                    'n_valid_special': n_sp,
                    'n_valid_control': n_ct,
                })

                contrast_rows.append({
                    'delta_exp': kexp,
                    'delta': f"1e-{kexp}",
                    'backend': chosen_backend,
                    'lock': lock,
                    'side': side,
                    'metric': f"{metric}_diff (special-control)",
                    'mean': m_df,
                    'ci_lo': lo_df,
                    'ci_hi': hi_df,
                    'std': std_df,
                    'se': se_df,
                    'z': z_df,
                    'ci_excludes_zero': ci_excludes_zero,
                    'n_valid': n_df,
                    'ok_rate': ok_rate,
                    'detect_rate': detect_rate,
                })

        print(f"done delta=1e-{kexp} backend={chosen_backend}")

    # Write outputs
    per_rep_path = f"{out_prefix}_per_rep.csv"
    summary_path = f"{out_prefix}_summary.csv"
    contrasts_path = f"{out_prefix}_contrasts.csv"

    # per-rep
    if per_rep_rows:
        with open(per_rep_path, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(per_rep_rows[0].keys()))
            w.writeheader()
            w.writerows(per_rep_rows)

    # summary
    if summary_rows:
        with open(summary_path, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(summary_rows[0].keys()))
            w.writeheader()
            w.writerows(summary_rows)

    # contrasts
    if contrast_rows:
        with open(contrasts_path, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(contrast_rows[0].keys()))
            w.writeheader()
            w.writerows(contrast_rows)

    # ---------------- Trust-region boundary summary ----------------
    # A "trusted" delta is one where the effect is both numerically resolvable
    # (detect_rate) and (optionally) statistically resolvable (CI excludes 0).
    # We summarize the largest exponent (smallest delta) still in the trusted region.
    def is_trusted(row: Dict) -> bool:
        if not math.isfinite(float(row.get('ok_rate', float('nan')))):
            return False
        if float(row.get('ok_rate', 0.0)) < 1e-12:
            return False
        if float(row.get('detect_rate', 0.0)) < trust_detect:
            return False
        if trust_require_ci and R > 1:
            return int(row.get('ci_excludes_zero', 0)) == 1
        return True

    trust_map: Dict[Tuple[str, str, str], Dict[int, bool]] = {}
    for row in contrast_rows:
        metric = str(row.get('metric', ''))
        if not metric.endswith('diff (special-control)'):
            continue
        metric_base = metric.split('_diff', 1)[0]
        key = (str(row.get('lock')), str(row.get('side')), metric_base)
        exp = int(row.get('delta_exp'))
        trust_map.setdefault(key, {})[exp] = is_trusted(row)

    if trust_map:
        print("\nTrust-region boundary (largest exponent k such that delta=1e-k remains trusted):")
        for (lock, side, metric_base), exp_ok in sorted(trust_map.items()):
            exps = sorted(exp_ok.keys())
            # find max exp that is trusted
            ok_exps = [e for e in exps if exp_ok.get(e, False)]
            if not ok_exps:
                print(f"  {lock}/{side}/{metric_base}: none trusted in [{delta_exp_min},{delta_exp_max}]")
                continue
            k_max = max(ok_exps)
            # first failing exp after k_max, if any
            k_fail = k_max + 1 if (k_max + 1) in exp_ok and not exp_ok.get(k_max + 1, False) else None
            msg = f"  {lock}/{side}/{metric_base}: trusted through k={k_max} (delta>=1e-{k_max})"
            if k_fail is not None:
                msg += f"; fails at k={k_fail}"
            print(msg)

    print("\nWrote:")
    print(" ", per_rep_path)
    print(" ", summary_path)
    print(" ", contrasts_path)


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser()
    ap.add_argument('--R', type=int, default=1024, help='replicates per delta')
    ap.add_argument('--delta-exp-min', type=int, default=1, help='min exponent k for delta=1e-k')
    ap.add_argument('--delta-exp-max', type=int, default=12, help='max exponent k for delta=1e-k')
    ap.add_argument("--delta-mode", type=str, default="b_only", choices=["b_only", "antisym"])
    ap.add_argument('--sigmaA', type=float, default=0.0, help='noise std for A (pi)')
    ap.add_argument('--sigmaB', type=float, default=0.0, help='noise std for B (e)')
    ap.add_argument('--seed', type=int, default=0, help='rng seed')
    ap.add_argument('--backend', type=str, default='auto', choices=['auto', 'numpy', 'mp'],
                    help='backend selection')
    ap.add_argument('--float-threshold', type=float, default=1e-20,
                    help='if backend=auto, use mpmath when delta < this threshold')
    ap.add_argument('--mp-extra-dps', type=int, default=60,
                    help='extra decimal digits beyond -log10(delta) for mpmath')
    ap.add_argument('--eps-s', type=float, default=1e-30,
                    help='epsilon in log(|f\'|+eps)')
    ap.add_argument('--allow-complex-locks', action='store_true', default=True,
                    help='allow complex lock points for f(x)=-1 (default: on)')
    ap.add_argument('--no-complex-locks', action='store_false', dest='allow_complex_locks',
                    help='disable complex lock points (real locks only)')
    ap.add_argument('--trust-detect', type=float, default=0.95,
                    help='detect_rate threshold to consider a delta numerically trusted')
    ap.add_argument('--trust-require-ci', action='store_true', default=False,
                    help='also require CI to exclude 0 (only meaningful when R>1)')
    ap.add_argument('--out-prefix', type=str, default='threeway_pi_e_local', help='output prefix')
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    if args.backend in ('auto', 'mp') and mp is None:
        raise RuntimeError('mpmath is required for mp/auto backend but not installed')

    run_scan(
        R=args.R,
        delta_exp_min=args.delta_exp_min,
        delta_exp_max=args.delta_exp_max,
        delta_mode=args.delta_mode,
        sigmaA=args.sigmaA,
        sigmaB=args.sigmaB,
        seed=args.seed,
        backend=args.backend,
        float_threshold=args.float_threshold,
        mp_extra_dps=args.mp_extra_dps,
        eps_s=args.eps_s,
        out_prefix=args.out_prefix,
        allow_complex_locks=args.allow_complex_locks,
        trust_detect=args.trust_detect,
        trust_require_ci=args.trust_require_ci,
    )


if __name__ == '__main__':
    main()
