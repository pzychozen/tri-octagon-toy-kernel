import glob
import numpy as np
import pandas as pd

OUTDIR = "outputs_patch39_unified"   # adjust if needed
WINDOW = 2000                        # steps per window (tune as you like)

def shannon_entropy(p: np.ndarray) -> float:
    p = np.asarray(p, dtype=float)
    s = p.sum()
    if s <= 0:
        return 0.0
    p = p / s
    p = p[p > 0]
    return float(-(p * np.log(p)).sum())

rows = []

for path in glob.glob(f"{OUTDIR}/events_seed*.csv"):
    ev = pd.read_csv(path)
    ev = ev[ev["event_type"] == "emit"].copy()
    ev["channel"] = ev["channel"].astype(int)
    if ev.empty:
        continue

    seed = int(ev["seed"].iloc[0])

    # bucket by time window
    ev["w"] = (ev["step"] // WINDOW).astype(int)

    for w, g in ev.groupby("w"):
        # channel counts in this window
        counts = g["channel"].value_counts().reindex([0,1,2], fill_value=0).to_numpy(dtype=float)
        H = shannon_entropy(counts)
        bits = H / np.log(2.0)
        n_emit = int(len(g))

        rows.append({
            "seed": seed,
            "window": int(w),
            "step_lo": int(w * WINDOW),
            "step_hi": int((w+1) * WINDOW - 1),
            "n_emit_events": n_emit,
            "ch0": int(counts[0]),
            "ch1": int(counts[1]),
            "ch2": int(counts[2]),
            "H_nats": H,
            "H_bits": bits,
        })

df = pd.DataFrame(rows)
out = f"{OUTDIR}/window_entropy.csv"
df.to_csv(out, index=False)
print(f"[OK] wrote {out}")

# quick summary
if not df.empty:
    print("\n=== Window entropy summary ===")
    print(df.groupby("seed").agg(
        windows=("window", "count"),
        H_mean=("H_nats", "mean"),
        H_median=("H_nats", "median"),
        H_max=("H_nats", "max"),
        emit_mean=("n_emit_events", "mean"),
    ).reset_index().to_string(index=False))
