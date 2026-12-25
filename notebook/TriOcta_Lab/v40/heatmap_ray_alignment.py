# heatmap_ray_alignment.py
# Creates heatmaps from outputs_patch39_unified/ray_alignment_summary.csv
# Uses matplotlib only (no seaborn).

import os
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt


def _pivot(df: pd.DataFrame, value_col: str, traj_class: str | None):
    d = df.copy()
    if traj_class is not None:
        d = d[d["traj_class"] == traj_class].copy()

    # Make sure numeric types are clean
    d["lambda_phase"] = pd.to_numeric(d["lambda_phase"], errors="coerce")
    d["channel"] = pd.to_numeric(d["channel"], errors="coerce").astype("Int64")

    # Rows = channel, Cols = lambda
    p = d.pivot_table(
        index="channel",
        columns="lambda_phase",
        values=value_col,
        aggfunc="mean",
    ).sort_index(axis=0).sort_index(axis=1)

    return p


def _plot_heatmap(pivot: pd.DataFrame, title: str, outpath: str, fmt: str = "{:.3f}"):
    if pivot.empty or not pivot.notna().any().any():
        print("No samples for", title)
        return
    arr = pivot.to_numpy(dtype=float)

    fig, ax = plt.subplots(figsize=(12, 3.5))
    im = ax.imshow(arr, aspect="auto", interpolation="nearest")

    # Axis labels
    ax.set_title(title)
    ax.set_xlabel("lambda_phase")
    ax.set_ylabel("channel")

    # Ticks
    ax.set_yticks(np.arange(pivot.shape[0]))
    ax.set_yticklabels([str(i) for i in pivot.index.tolist()])

    ax.set_xticks(np.arange(pivot.shape[1]))
    # Keep the x labels compact (2 decimals)
    ax.set_xticklabels([f"{x:.2f}" for x in pivot.columns.to_list()], rotation=45, ha="right")

    # Colorbar
    fig.colorbar(im, ax=ax, fraction=0.03, pad=0.02)

    # Cell annotations (optional but useful)
    for i in range(pivot.shape[0]):
        for j in range(pivot.shape[1]):
            v = arr[i, j]
            if np.isfinite(v):
                ax.text(j, i, fmt.format(v), ha="center", va="center", fontsize=8)

    fig.tight_layout()
    fig.savefig(outpath, dpi=200)
    plt.close(fig)
    print(f"[OK] wrote {outpath}")


def main():
    base = "outputs_patch39_unified"
    csv_path = os.path.join(base, "ray_alignment_summary.csv")
    if not os.path.exists(csv_path):
        raise FileNotFoundError(f"Missing file: {csv_path}")

    df = pd.read_csv(csv_path)

    # Choose which fields you want as heatmaps:
    value_cols = [
        "dist_mean",
        "dist_median",
        "frac_le_5deg",
        "frac_le_10deg",
        "frac_le_15deg",
    ]

    out_dir = os.path.join(base, "plots_ray_heatmaps")
    os.makedirs(out_dir, exist_ok=True)

    # 1) Heatmaps per class (escape vs grazing)
    for value_col in value_cols:
        for cls in ["escape", "grazing"]:
            p = _pivot(df, value_col=value_col, traj_class=cls)
            outpath = os.path.join(out_dir, f"heatmap_{value_col}_{cls}.png")
            _plot_heatmap(
                p,
                title=f"{value_col} heatmap (traj_class={cls})",
                outpath=outpath,
                fmt="{:.3f}" if "frac_" not in value_col else "{:.3f}",
            )

    # 2) Optional: difference heatmap (escape - grazing)
    for value_col in value_cols:
        p_e = _pivot(df, value_col=value_col, traj_class="escape")
        p_g = _pivot(df, value_col=value_col, traj_class="grazing")

        # Align in case some lambdas/channels are missing
        p_e, p_g = p_e.align(p_g, join="outer")
        p_diff = p_e - p_g

        outpath = os.path.join(out_dir, f"heatmap_{value_col}_escape_minus_grazing.png")
        _plot_heatmap(
            p_diff,
            title=f"{value_col} heatmap (escape - grazing)",
            outpath=outpath,
            fmt="{:.4f}" if "frac_" in value_col else "{:.4f}",
        )


if __name__ == "__main__":
    main()
