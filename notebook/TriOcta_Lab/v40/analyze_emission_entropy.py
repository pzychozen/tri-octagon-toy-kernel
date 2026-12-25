import numpy as np
import pandas as pd

SUMMARY = "outputs_patch39_unified/summary.csv"  # adjust if needed

def shannon_entropy(p: np.ndarray) -> float:
    """Shannon entropy in nats; p must sum to 1 or be all zeros."""
    p = np.asarray(p, dtype=float)
    s = p.sum()
    if s <= 0:
        return 0.0
    p = p / s
    p = p[p > 0]
    return float(-(p * np.log(p)).sum())

df = pd.read_csv(SUMMARY)

# Channels-per-emission event (same R you used, just computed here)
emit_total = df["emit_events_total"].clip(lower=1)
df["R_channels_per_event"] = (df["emit_ch0"] + df["emit_ch1"] + df["emit_ch2"]) / emit_total

# Channel distribution among emitted channels (normalized across channels)
# This answers: when emission happens, how spread is it across channels?
p = np.vstack([
    (df["emit_ch0"] / emit_total).to_numpy(),
    (df["emit_ch1"] / emit_total).to_numpy(),
    (df["emit_ch2"] / emit_total).to_numpy(),
]).T

# Normalize across channels (so p0+p1+p2=1 when any channel participates)
row_sum = p.sum(axis=1, keepdims=True)
p_norm = np.where(row_sum > 0, p / row_sum, 0.0)

df["H_channels"] = [shannon_entropy(row) for row in p_norm]  # nats
df["H_channels_bits"] = df["H_channels"] / np.log(2.0)

# Helpful references
df["H_max_nats"] = np.log(3.0)
df["H_max_bits"] = np.log(3.0) / np.log(2.0)

# Aggregate by lambda
agg = df.groupby("lambda_phase").agg(
    n_runs=("seed", "count"),
    n_with_emission=("emit_events_total", lambda x: int((x > 0).sum())),
    R_mean=("R_channels_per_event", "mean"),
    R_median=("R_channels_per_event", "median"),
    H_mean=("H_channels", "mean"),
    H_median=("H_channels", "median"),
    Hbits_mean=("H_channels_bits", "mean"),
    Hbits_median=("H_channels_bits", "median"),
    emit_mean=("emit_events_total", "mean"),
).reset_index()

print("\n=== Per-lambda aggregate (R and entropy) ===")
print(agg.to_string(index=False))

# Save enriched CSV for the paper / plots
out = SUMMARY.replace(".csv", "_with_R_entropy.csv")
df.to_csv(out, index=False)
print(f"\nWrote: {out}")

# Optional: show most balanced runs
top = df.sort_values("H_channels", ascending=False).head(10)
print("\nTop H_channels runs:")
print(top[["seed","lambda_phase","emit_events_total","R_channels_per_event","H_channels","H_channels_bits"]].to_string(index=False))
