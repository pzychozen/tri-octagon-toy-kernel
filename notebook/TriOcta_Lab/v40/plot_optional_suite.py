from __future__ import annotations
from pathlib import Path
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

ROOT = Path("outputs_dt_optional_suite") / "_aggregated"
OUTP = ROOT / "plots"
OUTP.mkdir(parents=True, exist_ok=True)

ray = pd.read_csv(ROOT / "ray_event_alignment_all.csv", low_memory=False)
summ = pd.read_csv(ROOT / "summary_all.csv", low_memory=False)

# normalize coherence label
def coh_label(df: pd.DataFrame) -> pd.Series:
    cmin = df["coherence_min"].fillna(-1.0)
    base = df["coh_mode"].astype(str)
    return base + cmin.map(lambda x: "" if x < 0 else f"_cmin_{x:g}")

ray["coh_label"] = coh_label(ray)
summ["coh_label"] = coh_label(summ)

metrics = ["dist_mean","dist_median","frac_le_2deg","frac_le_5deg","frac_le_10deg","frac_le_15deg"]

def heatmap(grid: pd.DataFrame, title: str, filename: str, cbar_label: str):
    fig, ax = plt.subplots()
    im = ax.imshow(grid.values, aspect="auto")
    ax.set_title(title)
    ax.set_xticks(range(len(grid.columns)))
    ax.set_xticklabels([str(c) for c in grid.columns], rotation=45, ha="right")
    ax.set_yticks(range(len(grid.index)))
    ax.set_yticklabels([str(i) for i in grid.index])
    ax.set_xlabel("gap_width_deg")
    ax.set_ylabel("dt")
    fig.colorbar(im, ax=ax, label=cbar_label)
    fig.tight_layout()
    fig.savefig(OUTP / filename, dpi=170)
    plt.close(fig)

# --- Heatmaps: dt vs gap width, per (channel, coherence)
for (ch, coh), g in ray.groupby(["channel","coh_label"]):
    for m in metrics:
        grid = g.pivot_table(index="dt", columns="gap_width_deg", values=m, aggfunc="mean").sort_index()
        if grid.empty:
            continue
        title = f"{m} (event Phi_coll ray-dist) | ch={ch} | {coh}"
        fn = f"heat_{m}_ch{ch}_{coh}.png"
        heatmap(grid, title, fn, m)

print(f"[OK] wrote heatmaps to {OUTP}")

# --- dt invariance summary (std across dt, where T_total is constant)
inv_cols = ["gap_width_deg","coh_label","channel"]
inv = ray.groupby(inv_cols).agg(
    n_runs=("dt","count"),
    T_unique=("T_total","nunique"),
    dist_mean_std=("dist_mean","std"),
    frac10_std=("frac_le_10deg","std"),
    frac5_std=("frac_le_5deg","std"),
).reset_index()

inv_fixedT = inv[(inv["n_runs"] >= 3) & (inv["T_unique"] == 1)].copy()
inv_fixedT.to_csv(ROOT / "dt_invariance_event_ray.csv", index=False)
print("[OK] wrote dt_invariance_event_ray.csv")

# quick plot: frac10 std distribution
if len(inv_fixedT) > 0:
    fig, ax = plt.subplots()
    ax.hist(inv_fixedT["frac10_std"].dropna().to_numpy(), bins=30)
    ax.set_title("dt-invariance check (fixed T): std(frac_le_10deg) across dt")
    ax.set_xlabel("std across dt")
    ax.set_ylabel("count of (gap,coh,ch) slices")
    fig.tight_layout()
    fig.savefig(OUTP / "dt_invariance_frac10_std_hist.png", dpi=170)
    plt.close(fig)
    print("[OK] wrote dt_invariance_frac10_std_hist.png")

# --- Optional: emission rate per unit time (from summary_all.csv)
# emit_events_total / T_total aggregated over seeds
if "emit_events_total" in summ.columns:
    rate = summ.copy()
    rate["emit_rate_per_time"] = rate["emit_events_total"].astype(float) / rate["T_total"].astype(float)
    rate2 = rate.groupby(["dt","gap_width_deg","coh_label"]).agg(
        emit_rate_mean=("emit_rate_per_time","mean"),
        emit_rate_std=("emit_rate_per_time","std"),
        n_seeds=("seed","count"),
    ).reset_index()
    rate2.to_csv(ROOT / "emit_rate_per_time.csv", index=False)
    print("[OK] wrote emit_rate_per_time.csv")
