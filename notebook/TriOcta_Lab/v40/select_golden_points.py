# select_golden_points.py (robust for ultra scans where vrec_mean may be NaN)
import json
import numpy as np
import pandas as pd
from pathlib import Path

# POINT THIS AT YOUR ULTRA CSV
SCAN_CSV = "outputs/wide_scan_triocta_ultra.csv"   # <- change to your actual ultra filename
OUT_JSON = "golden/golden_points.json"
Path("golden").mkdir(exist_ok=True)

def first_existing(df, cols):
    for c in cols:
        if c in df.columns:
            return c
    return None

def stable_mask(df):
    # If these flags exist, use them
    has_any_flag = any(c in df.columns for c in ["has_nan", "omega_blowup", "kappa_runaway", "z_runaway"])
    if has_any_flag:
        return (
            (df.get("has_nan", 0) == 0) &
            (df.get("omega_blowup", 0) == 0) &
            (df.get("kappa_runaway", 0) == 0) &
            (df.get("z_runaway", 0) == 0)
        )

    # Fallback: if flags are missing, use completion-based heuristic
    # (works if your scanner writes n_steps_completed)
    if "n_steps_completed" in df.columns and "n_steps" in df.columns:
        return df["n_steps_completed"] >= df["n_steps"]

    # Last fallback: treat rows as "stable candidates" if core params are finite
    return np.isfinite(df["eps"]) & np.isfinite(df["g"]) & np.isfinite(df["k3_scale"]) & np.isfinite(df["dt"])

df = pd.read_csv(SCAN_CSV)

# required param columns
req = ["eps", "g", "k3_scale", "dt", "seed"]
for c in req:
    assert c in df.columns, f"Missing required column: {c}"

# detect (optional) vrec column, but DO NOT require it
vcol = first_existing(df, ["vrec_mean", "v_rec_mean", "vrec_max", "v_rec_max"])

# print diagnostics about vrec availability
if vcol is None:
    print("[golden_select] No vrec column found. Selecting goldens from stability + parameter geometry only.")
else:
    finite_frac = np.isfinite(df[vcol]).mean()
    print(f"[golden_select] vcol={vcol} finite_frac={finite_frac:.6f} (if ~0, edge-of-chaos must be selected by boundary geometry)")

stable = df[stable_mask(df)].copy()
print(f"[golden_select] stable candidates: {len(stable)} / {len(df)}")
assert len(stable) > 0, "No stable rows found. Check your stability flags or scan output."

# -------------------------
# Designed golden set (12 points):
#   - 4 stable core (low eps)
#   - 4 edge-ish (high eps but still stable, near knee band)
#   - 2 near-knee (just below eps*)
#   - 2 expected-fail controls (above eps*, picked from full df)
# -------------------------

eps_star = 0.2447  # your empirically meaningful knee

def sample_rows(d, n, sort_key=None, ascending=True):
    if len(d) == 0:
        return d.head(0)
    if sort_key is not None and sort_key in d.columns:
        return d.sort_values(sort_key, ascending=ascending).head(n)
    return d.sample(n=min(n, len(d)), random_state=123)

# Stable core: lowest eps, spread in g/k3 if possible
core_pool = stable[stable["eps"] <= 1e-2]
core = sample_rows(core_pool, 4, sort_key="eps", ascending=True)

# Edge-ish: stable and near (0.15..0.23) eps band
edge_pool = stable[(stable["eps"] >= 0.15) & (stable["eps"] <= 0.23)]
# If vrec exists and has any finite values, use it; otherwise use high-eps boundary score
if vcol is not None and np.isfinite(edge_pool.get(vcol, np.nan)).any():
    edge = edge_pool[np.isfinite(edge_pool[vcol])].sort_values(vcol, ascending=False).head(4)
else:
    edge_pool = edge_pool.copy()
    edge_pool["_boundary_score"] = (
        np.log10(edge_pool["eps"].clip(lower=1e-12)) * 1.0 +
        edge_pool["g"] * 0.6 +
        edge_pool["k3_scale"] * 0.25
    )
    edge = edge_pool.sort_values("_boundary_score", ascending=False).head(4)

# Near-knee (stable, just below eps*)
knee_pool = stable[(stable["eps"] >= (eps_star - 0.02)) & (stable["eps"] <= (eps_star - 1e-4))]
knee_pool = knee_pool.copy()
knee_pool["_knee_dist"] = np.abs(knee_pool["eps"] - (eps_star - 5e-4))
near_knee = knee_pool.sort_values("_knee_dist", ascending=True).head(2)

# Expected-fail controls (from FULL df, not stable): just above eps*
# Pick two rows above eps* with large g/k3 (more likely to fail)
fail_pool = df[df["eps"] >= (eps_star + 0.01)].copy()
if len(fail_pool) == 0:
    expected_fail = fail_pool.head(0)
else:
    fail_pool["_fail_score"] = (
        np.log10(fail_pool["eps"].clip(lower=1e-12)) * 1.0 +
        fail_pool["g"] * 0.7 +
        fail_pool["k3_scale"] * 0.3
    )
    expected_fail = fail_pool.sort_values("_fail_score", ascending=False).head(2)

def pack(label, subdf):
    out = []
    for _, r in subdf.iterrows():
        out.append({
            "label": label,
            "seed": int(r["seed"]),
            "eps": float(r["eps"]),
            "g": float(r["g"]),
            "k3_scale": float(r["k3_scale"]),
            "dt": float(r["dt"]),
        })
    return out

goldens = {
    "scan_csv": SCAN_CSV,
    "eps_star": eps_star,
    "vcol_used": vcol,
    "points": (
        pack("stable_core", core) +
        pack("edge_band", edge) +
        pack("near_knee", near_knee) +
        pack("expected_fail", expected_fail)
    )
}

Path(OUT_JSON).write_text(json.dumps(goldens, indent=2), encoding="utf-8")
print(f"[golden_select] wrote {OUT_JSON} with {len(goldens['points'])} points")
