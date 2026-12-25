import pandas as pd
import numpy as np

CSV_PATH = "outputs/wide_scan_triocta.csv"  # change if needed

df = pd.read_csv(CSV_PATH)

print("Rows:", len(df), "Cols:", len(df.columns))
print("Columns:", list(df.columns))

# ---- Detect "unstable" runs robustly ----
flag_cols = [c for c in df.columns if any(k in c.lower() for k in ["nan", "blow", "runaway", "unstable", "completed"])]
print("\nFlag-like columns:", flag_cols)

def stable_mask(d):
    m = np.ones(len(d), dtype=bool)

    # If explicit flags exist, use them
    for c in d.columns:
        lc = c.lower()
        if lc in ("has_nan", "nan", "has_inf"):
            m &= (d[c].astype(int) == 0)
        if "blow" in lc or "runaway" in lc or "unstable" in lc:
            m &= (d[c].astype(int) == 0)

    # If v_rec exists, require finite
    for c in ["vrec_mean", "v_rec_mean", "vrec_max", "v_rec_max"]:
        if c in d.columns:
            m &= np.isfinite(d[c])

    return m

stable = stable_mask(df)
print("\nStable runs:", int(stable.sum()), "/", len(df))

# ---- Quick what drives instability? view (top correlations) ----
# Pick numeric columns only
num = df.select_dtypes(include=[np.number]).copy()
num["is_stable"] = stable.astype(int)

# Correlate each numeric feature with stability (rough heuristic)
corr = num.corr(numeric_only=True)["is_stable"].drop("is_stable").sort_values()
print("\nMost negative correlation with stability (destabilizers):")
print(corr.head(12))
print("\nMost positive correlation with stability (stabilizers):")
print(corr.tail(12))

# ---- Pick candidate reference points for Patch #5 ----
# Choose stable runs with low v_rec (calm attractor) and high v_rec (edge/active)
vcol = None
for c in ["vrec_mean", "v_rec_mean"]:
    if c in df.columns:
        vcol = c
        break

if vcol is not None and stable.any():
    stable_df = df[stable].copy()
    stable_df = stable_df.replace([np.inf, -np.inf], np.nan).dropna(subset=[vcol])

    calm = stable_df.nsmallest(5, vcol)
    wild = stable_df.nlargest(5, vcol)

    print("\n--- Candidate CALM reference points (stable, low v_rec) ---")
    print(calm[[c for c in calm.columns if c in ("run_id","seed",vcol)] + [c for c in calm.columns if c.startswith("eps") or c=="g" or "dt" in c or "k3" in c]].head())

    print("\n--- Candidate ACTIVE reference points (stable, high v_rec) ---")
    print(wild[[c for c in wild.columns if c in ("run_id","seed",vcol)] + [c for c in wild.columns if c.startswith("eps") or c=="g" or "dt" in c or "k3" in c]].head())
else:
    print("\nNo v_rec column detected (or no stable runs). adapt the analyzer to your schema.")
