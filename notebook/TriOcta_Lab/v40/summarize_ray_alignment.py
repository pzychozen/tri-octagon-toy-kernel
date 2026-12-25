import glob, os
import pandas as pd
import numpy as np

files = glob.glob(os.path.join("outputs_patch39_unified", "**", "seed_trajectories_seed*.csv"), recursive=True)
df = pd.concat((pd.read_csv(f) for f in files), ignore_index=True)

df = df.dropna(subset=["lambda_phase","channel","traj_class","dist_to_ray_deg"])
df["dist_to_ray_deg"] = df["dist_to_ray_deg"].astype(float)

thresholds = [2, 5, 10, 15, 30]  # degrees

rows = []
for (lam, ch, cls), g in df.groupby(["lambda_phase","channel","traj_class"]):
    out = {
        "lambda_phase": lam,
        "channel": int(ch),
        "traj_class": cls,
        "n": int(len(g)),
        "dist_mean": float(g["dist_to_ray_deg"].mean()),
        "dist_median": float(g["dist_to_ray_deg"].median()),
    }
    for t in thresholds:
        out[f"frac_le_{t}deg"] = float((g["dist_to_ray_deg"] <= t).mean())
    rows.append(out)

res = pd.DataFrame(rows).sort_values(["lambda_phase","channel","traj_class"])
outpath = os.path.join("outputs_patch39_unified", "ray_alignment_summary.csv")
res.to_csv(outpath, index=False)
print("[OK] wrote", outpath)
print(res.head(48))
