import os
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

CSV = r"outputs_locate\summary_all.csv"   # <-- change to your path
OUTDIR = r"outputs_locate\plots"          # <-- change if you want
os.makedirs(OUTDIR, exist_ok=True)

df = pd.read_csv(CSV)

# Convenience
T = int(df["n_steps"].max()) - 1  # expected horizon step index (e.g. 39999)
df["survived_full"] = (df["finite_last_step"] >= T).astype(int)

# If "censored" is recorded as end+1 (e.g. 40000), treat that as "never happened"
df["has_emit"] = (df["t_first_emit"] <= T).astype(int)

# ---------- Plot 1: Survival curves by g ----------
# Choose a few representative g values evenly spaced
gs = np.sort(df["g"].unique())
if len(gs) > 8:
    pick_idx = np.linspace(0, len(gs)-1, 6).round().astype(int)
    g_pick = gs[pick_idx]
else:
    g_pick = gs

t_grid = np.linspace(0, T, 200).astype(int)

plt.figure()
for g in g_pick:
    sub = df[df["g"] == g]
    nfinite = sub["finite_last_step"].to_numpy()
    # Survival function: fraction with finite_last_step >= t
    S = np.array([(nfinite >= t).mean() for t in t_grid])
    plt.plot(t_grid, S, label=f"g={g:g}")

plt.xlabel("step t")
plt.ylabel("fraction with finite_last_step ≥ t")
plt.title("Survival curves Σ_g(t)")
plt.legend()
plt.tight_layout()
plt.savefig(os.path.join(OUTDIR, "survival_curves.png"), dpi=200)
plt.close()

# ---------- Plot 2: finite_last_step summary vs g ----------
grp = df.groupby("g")["finite_last_step"]
summary = pd.DataFrame({
    "mean": grp.mean(),
    "median": grp.median(),
    "p10": grp.quantile(0.10),
    "p90": grp.quantile(0.90),
    "n": grp.size(),
}).reset_index()

plt.figure()
plt.plot(summary["g"], summary["median"], marker="o")
# error band using 10–90% quantiles (robust)
plt.fill_between(summary["g"], summary["p10"], summary["p90"], alpha=0.2)
plt.xlabel("g")
plt.ylabel("finite_last_step")
plt.title("finite_last_step vs g (median, 10–90% band)")
plt.tight_layout()
plt.savefig(os.path.join(OUTDIR, "finite_last_step_vs_g.png"), dpi=200)
plt.close()

# ---------- Plot 3: Heatmap mean finite_last_step over (g, eps) ----------
# Only meaningful if eps has >1 unique value
if df["eps"].nunique() > 1:
    pivot = df.pivot_table(
        index="eps", columns="g", values="finite_last_step", aggfunc="mean"
    ).sort_index().sort_index(axis=1)

    plt.figure()
    plt.imshow(pivot.values, aspect="auto", origin="lower")
    plt.xticks(range(pivot.shape[1]), [f"{x:g}" for x in pivot.columns], rotation=90)
    plt.yticks(range(pivot.shape[0]), [f"{y:g}" for y in pivot.index])
    plt.xlabel("g")
    plt.ylabel("eps")
    plt.title("Mean finite_last_step heatmap")
    plt.colorbar(label="mean finite_last_step")
    plt.tight_layout()
    plt.savefig(os.path.join(OUTDIR, "heatmap_mean_finite_last_step.png"), dpi=200)
    plt.close()

# ---------- Plot 4: Emission vs survival ----------
plt.figure()
plt.scatter(df["finite_last_step"], df["emit_events_total"], s=10, alpha=0.5)
plt.xlabel("finite_last_step")
plt.ylabel("emit_events_total")
plt.title("Emission activity vs survival time")
plt.tight_layout()
plt.savefig(os.path.join(OUTDIR, "emit_vs_finite_last_step.png"), dpi=200)
plt.close()

# Optional quick text summary
print("Rows:", len(df))
print("g values:", df["g"].nunique(), "eps values:", df["eps"].nunique())
print("Full survivors:", df["survived_full"].mean())
print("Has any emission:", df["has_emit"].mean())
print("Wrote plots to:", OUTDIR)
