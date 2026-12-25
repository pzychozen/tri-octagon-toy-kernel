import glob
import os
import pandas as pd
import matplotlib.pyplot as plt

# Adjust if your trajectory CSVs live somewhere else
files = glob.glob(os.path.join("outputs_patch39_unified", "**", "seed_trajectories_seed*.csv"), recursive=True)
if not files:
    raise SystemExit("No seed_trajectories_seed*.csv files found under outputs_patch39_unified/")

df = pd.concat((pd.read_csv(f) for f in files), ignore_index=True)

needed = {"lambda_phase", "channel", "traj_class", "dist_to_ray_deg"}
missing = needed - set(df.columns)
if missing:
    raise SystemExit(f"Missing columns: {missing}")

# Keep only what we need, drop NaNs
df = df[list(needed)].dropna()

# Make a simple plot per lambda: boxplot dist_to_ray_deg by (channel, traj_class)
lambdas = sorted(df["lambda_phase"].unique())

outdir = os.path.join("outputs_patch39_unified", "plots")
os.makedirs(outdir, exist_ok=True)

for lam in lambdas:
    sub = df[df["lambda_phase"] == lam].copy()
    if sub.empty:
        continue

    # Build grouped lists in a stable order
    groups = []
    labels = []
    for ch in sorted(sub["channel"].unique()):
        for tc in ["grazing", "escape"]:
            g = sub[(sub["channel"] == ch) & (sub["traj_class"] == tc)]["dist_to_ray_deg"].values
            if len(g) == 0:
                continue
            groups.append(g)
            labels.append(f"ch{ch}-{tc}")

    if not groups:
        continue

    plt.figure()
    plt.boxplot(groups, labels=labels, showfliers=False)
    plt.ylabel("dist_to_ray_deg")
    plt.title(f"dist_to_ray_deg by channel & class (lambda={lam:.2f})")
    plt.xticks(rotation=45, ha="right")
    plt.tight_layout()
    plt.savefig(os.path.join(outdir, f"dist_to_ray_lambda_{lam:.2f}.png"), dpi=200)
    plt.close()

print(f"[OK] wrote plots to {outdir}")
