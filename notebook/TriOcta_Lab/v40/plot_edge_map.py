# plot_edge_map.py
# Reads edge_map.csv produced by edge_map.py and outputs a small set of
# publication-friendly plots for Patch 3.7 / 3.8 boundary story.

from __future__ import annotations

import os
import math
import argparse
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

def _safe_log10(x: pd.Series) -> pd.Series:
    x = pd.to_numeric(x, errors="coerce")
    x = x.where(np.isfinite(x))
    x = x.where(x > 0)
    return np.log10(x)

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--csv", default="edge_map.csv", help="Input CSV from edge_map.py")
    ap.add_argument("--outdir", default="edge_plots", help="Directory to write PNGs")
    args = ap.parse_args()

    df = pd.read_csv(args.csv)

    os.makedirs(args.outdir, exist_ok=True)

    # Basic sanitation
    for col in ["gcrit", "eps", "k3_scale", "seed", "crit_finite_prefix_len", "crit_vrec_mean", "crit_vrec_p95",
                "crit_finite_frac_Omega", "crit_finite_frac_kappa", "crit_finite_frac_J"]:
        if col in df.columns:
            df[col] = pd.to_numeric(df[col], errors="coerce")

    # --- Plot 1: gcrit distribution (seed invariance / spread) ---
    if "gcrit" in df.columns:
        plt.figure()
        g = df["gcrit"].dropna()
        plt.hist(g, bins=25)
        plt.xlabel("gcrit (estimated)")
        plt.ylabel("count")
        plt.title("Estimated stability boundary (gcrit) distribution")
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "01_gcrit_hist.png"), dpi=200)
        plt.close()

    # --- Plot 2: gcrit vs seed (visually shows seed invariance) ---
    if "seed" in df.columns and "gcrit" in df.columns:
        plt.figure()
        plt.scatter(df["seed"], df["gcrit"])
        plt.xlabel("seed")
        plt.ylabel("gcrit")
        plt.title("gcrit vs seed")
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "02_gcrit_vs_seed.png"), dpi=200)
        plt.close()

    # --- Plot 3: finite-prefix length (metastable lifetime proxy) ---
    if "crit_finite_prefix_len" in df.columns:
        plt.figure()
        x = df["crit_finite_prefix_len"].dropna()
        plt.hist(x, bins=25)
        plt.xlabel("finite_prefix_len at failing point (steps)")
        plt.ylabel("count")
        plt.title("Delayed-onset instability: finite prefix length near boundary")
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "03_finite_prefix_hist.png"), dpi=200)
        plt.close()

    # --- Plot 4: lifetime vs v_rec activity (geometry agitation near boundary) ---
    if "crit_finite_prefix_len" in df.columns and "crit_vrec_p95" in df.columns:
        plt.figure()
        x = df["crit_finite_prefix_len"]
        y = df["crit_vrec_p95"]
        plt.scatter(x, y)
        plt.xlabel("finite_prefix_len at failing point (steps)")
        plt.ylabel("v_rec p95 (finite prefix)")
        plt.title("Geometry activity vs delayed failure (near boundary)")
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "04_prefix_vs_vrec_p95.png"), dpi=200)
        plt.close()

    # --- Plot 5: which channel fails first (counts) ---
    # Uses crit_first_bad_* and crit_first_bad_any
    needed = {"crit_first_bad_Omega", "crit_first_bad_kappa", "crit_first_bad_J"}
    if needed.issubset(df.columns):
        aO = pd.to_numeric(df["crit_first_bad_Omega"], errors="coerce")
        aK = pd.to_numeric(df["crit_first_bad_kappa"], errors="coerce")
        aJ = pd.to_numeric(df["crit_first_bad_J"], errors="coerce")

        first = []
        for o, k, j in zip(aO, aK, aJ):
            vals = {"Omega": o, "kappa": k, "J": j}
            # keep non-negative finite indices only
            vals = {name: v for name, v in vals.items() if np.isfinite(v) and v >= 0}
            if not vals:
                first.append("none")
            else:
                # smallest index wins
                first.append(min(vals, key=vals.get))

        s = pd.Series(first).value_counts()

        plt.figure()
        plt.bar(s.index.astype(str), s.values)
        plt.xlabel("first non-finite channel")
        plt.ylabel("count")
        plt.title("First channel to lose finiteness (near boundary)")
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "05_first_bad_channel.png"), dpi=200)
        plt.close()

    # --- Plot 6: log-scale blowup magnitudes (optional but tells story fast) ---
    # These can be enormous; log10 makes them readable.
    mag_cols = [
        ("crit_Omega_max", "log10(Omega_max)"),
        ("crit_kappa_max", "log10(kappa_max)"),
        ("crit_Jabs_max", "log10(|J|_max)"),
    ]
    present = [c for c, _ in mag_cols if c in df.columns]
    if present:
        plt.figure()
        for c, label in mag_cols:
            if c not in df.columns:
                continue
            z = _safe_log10(df[c])
            # drop NaNs
            z = z.dropna()
            if len(z) == 0:
                continue
            plt.hist(z, bins=25, alpha=0.6, label=label)
        plt.xlabel("log10 magnitude")
        plt.ylabel("count")
        plt.title("Boundary blow-up magnitudes (log scale)")
        plt.legend()
        plt.tight_layout()
        plt.savefig(os.path.join(args.outdir, "06_log_magnitudes.png"), dpi=200)
        plt.close()

    # --- Simple summary table for the patch notes ---
    summary_path = os.path.join(args.outdir, "summary.txt")
    with open(summary_path, "w", encoding="utf-8") as f:
        f.write(f"Rows: {len(df)}\n\n")
        if "gcrit" in df.columns:
            g = df["gcrit"].dropna()
            f.write("gcrit summary:\n")
            f.write(f"  mean = {g.mean():.6f}\n")
            f.write(f"  std  = {g.std():.6f}\n")
            f.write(f"  min  = {g.min():.6f}\n")
            f.write(f"  max  = {g.max():.6f}\n\n")

        if "crit_finite_prefix_len" in df.columns:
            x = df["crit_finite_prefix_len"].dropna()
            f.write("finite_prefix_len (at failing point) summary:\n")
            f.write(f"  mean = {x.mean():.2f}\n")
            f.write(f"  std  = {x.std():.2f}\n")
            f.write(f"  min  = {x.min():.0f}\n")
            f.write(f"  max  = {x.max():.0f}\n\n")

        if "g_bracket_width" in df.columns:
            bw = pd.to_numeric(df["g_bracket_width"], errors="coerce").dropna()
            if len(bw):
                f.write("bracket width summary:\n")
                f.write(f"  mean = {bw.mean():.6g}\n")
                f.write(f"  max  = {bw.max():.6g}\n\n")

    print(f"[plot] wrote plots + summary to: {args.outdir}")

if __name__ == "__main__":
    main()
