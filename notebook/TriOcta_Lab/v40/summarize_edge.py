#!/usr/bin/env python3
"""
summarize_edge_fixed.py

Summarize a sweep_edge.csv produced by explore_sweep.py.

For each (eps, k3_scale) block (and optionally seed), it reports:
- g_stable_max: maximum g observed with regime == "stable"
- g_fail_min:   minimum g observed with regime != "stable"
- first_bad_* at the first failing g (if present)
- boundary_width: g_fail_min - g_stable_max (if both present)

Robust to:
- NaNs in first_bad_* (prints blank instead of crashing)
- extra columns (ignored)
"""

from __future__ import annotations

import argparse
import sys
from typing import List

import numpy as np
import pandas as pd


def _require_columns(df: pd.DataFrame, cols: List[str]) -> None:
    missing = [c for c in cols if c not in df.columns]
    if missing:
        raise ValueError(f"Missing required column(s): {missing}")


def _as_int_or_blank(x) -> str:
    try:
        if pd.isna(x):
            return ""
        x = float(x)
        if not np.isfinite(x):
            return ""
        return str(int(round(x)))
    except Exception:
        return ""


def summarize(df: pd.DataFrame, group_keys: List[str], stable_label: str = "stable") -> pd.DataFrame:
    _require_columns(df, ["g", "regime"] + group_keys)

    d = df.copy()
    d["regime"] = d["regime"].astype(str)
    d["g"] = pd.to_numeric(d["g"], errors="coerce")

    for c in ["first_bad_Omega", "first_bad_kappa", "first_bad_J"]:
        if c in d.columns:
            d[c] = pd.to_numeric(d[c], errors="coerce")

    rows = []
    for keys, grp in d.groupby(group_keys, dropna=False):
        if not isinstance(keys, tuple):
            keys = (keys,)
        grp = grp.sort_values("g")

        stable = grp[grp["regime"] == stable_label]
        fail = grp[grp["regime"] != stable_label]

        g_stable_max = stable["g"].max() if len(stable) else np.nan
        g_fail_min = fail["g"].min() if len(fail) else np.nan

        fb_O = fb_k = fb_J = ""
        fail_regime = ""
        if np.isfinite(g_fail_min):
            f0 = grp.loc[grp["g"] == g_fail_min].iloc[0]
            fail_regime = str(f0.get("regime", ""))
            fb_O = _as_int_or_blank(f0.get("first_bad_Omega", np.nan))
            fb_k = _as_int_or_blank(f0.get("first_bad_kappa", np.nan))
            fb_J = _as_int_or_blank(f0.get("first_bad_J", np.nan))

        boundary_width = (g_fail_min - g_stable_max) if (np.isfinite(g_fail_min) and np.isfinite(g_stable_max)) else np.nan

        row = dict(zip(group_keys, keys))
        row.update({
            "g_stable_max": g_stable_max,
            "g_fail_min": g_fail_min,
            "boundary_width": boundary_width,
            "fail_regime_at_g_fail_min": fail_regime,
            "first_bad_Omega_at_g_fail_min": fb_O,
            "first_bad_kappa_at_g_fail_min": fb_k,
            "first_bad_J_at_g_fail_min": fb_J,
            "n_rows": int(len(grp)),
            "n_stable": int(len(stable)),
            "n_fail": int(len(fail)),
        })
        rows.append(row)

    return pd.DataFrame(rows).sort_values(group_keys).reset_index(drop=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--in", dest="inp", default="sweep_edge.csv", help="Input CSV (default: sweep_edge.csv)")
    ap.add_argument("--out", dest="out", default="sweep_edge_summary.csv", help="Output CSV (default: sweep_edge_summary.csv)")
    ap.add_argument("--by-seed", action="store_true", help="Group by seed as well (seed, eps, k3_scale) if seed column exists")
    ap.add_argument("--stable-label", default="stable", help='Regime label treated as stable (default: "stable")')
    ap.add_argument("--print", action="store_true", help="Print summary to stdout")
    args = ap.parse_args()

    df = pd.read_csv(args.inp)

    group_keys = ["eps", "k3_scale"]
    if args.by_seed and "seed" in df.columns:
        group_keys = ["seed"] + group_keys

    summary = summarize(df, group_keys=group_keys, stable_label=args.stable_label)
    summary.to_csv(args.out, index=False)

    if args.print:
        cols = group_keys + [
            "g_stable_max", "g_fail_min", "boundary_width",
            "fail_regime_at_g_fail_min",
            "first_bad_Omega_at_g_fail_min",
            "first_bad_kappa_at_g_fail_min",
            "first_bad_J_at_g_fail_min",
            "n_rows", "n_stable", "n_fail",
        ]
        print(summary[cols].to_string(index=False))

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
