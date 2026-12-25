import pandas as pd
import numpy as np

SUMMARY = "outputs_patch39_unified/summary.csv"  # change if needed

df = pd.read_csv(SUMMARY)

# Robust denominator
emit_total = df["emit_events_total"].clip(lower=1)

df["R_channels_per_event"] = (df["emit_ch0"] + df["emit_ch1"] + df["emit_ch2"]) / emit_total

# Also useful: how emissions are distributed
df["p_ch0"] = df["emit_ch0"] / emit_total
df["p_ch1"] = df["emit_ch1"] / emit_total
df["p_ch2"] = df["emit_ch2"] / emit_total

# Quick per-lambda summary
agg = df.groupby("lambda_phase").agg(
    n_runs=("seed", "count"),
    n_with_emission=("emit_events_total", lambda x: int((x > 0).sum())),
    R_mean=("R_channels_per_event", "mean"),
    R_median=("R_channels_per_event", "median"),
    R_std=("R_channels_per_event", "std"),
    emit_mean=("emit_events_total", "mean"),
    emit_median=("emit_events_total", "median"),
).reset_index()

print("\n=== Per-lambda aggregate ===")
print(agg.to_string(index=False))

# Pairwise comparison (lambda=0 vs each other lambda) by seed
baseline = df[df["lambda_phase"] == 0.0][["seed", "R_channels_per_event", "emit_events_total"]].rename(
    columns={"R_channels_per_event": "R0", "emit_events_total": "E0"}
)

for lam in sorted(df["lambda_phase"].unique()):
    if lam == 0.0:
        continue

    other = df[df["lambda_phase"] == lam][["seed", "R_channels_per_event", "emit_events_total"]].rename(
        columns={"R_channels_per_event": "R1", "emit_events_total": "E1"}
    )

    merged = baseline.merge(other, on="seed", how="inner")
    merged["dR"] = merged["R1"] - merged["R0"]
    merged["dE"] = merged["E1"] - merged["E0"]

    print(f"\n=== Seedwise delta: lambda {lam} vs 0.0 ===")
    print("dR stats:", merged["dR"].describe().to_string())
    print("dE stats:", merged["dE"].describe().to_string())

    # List the strongest movers
    movers = merged.sort_values("dR", ascending=False).head(10)
    print("\nTop +dR seeds:")
    print(movers[["seed", "R0", "R1", "dR", "E0", "E1", "dE"]].to_string(index=False))

    movers = merged.sort_values("dR", ascending=True).head(10)
    print("\nTop -dR seeds:")
    print(movers[["seed", "R0", "R1", "dR", "E0", "E1", "dE"]].to_string(index=False))

# Optional: save enriched CSV
out = SUMMARY.replace(".csv", "_with_R.csv")
df.to_csv(out, index=False)
print(f"\nWrote: {out}")
