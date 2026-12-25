from __future__ import annotations

import re
from pathlib import Path
import numpy as np
import pandas as pd

ROOT = Path("outputs_dt_optional_suite")
AGG = ROOT / "_aggregated"
AGG.mkdir(parents=True, exist_ok=True)

# dt_0p05_steps_20000_gap_30_coh_ON_cmin_1p2
FOLDER_RE = re.compile(
    r"dt_(?P<dt>\d+p\d+)_steps_(?P<steps>\d+)_gap_(?P<gap>\d+)_coh_(?P<coh>OFF|ON)(?:_cmin_(?P<cmin>\d+(?:p\d+)?))?$"
)

def p_to_float(s: str) -> float:
    return float(s.replace("p", "."))

def parse_folder(name: str) -> dict | None:
    m = FOLDER_RE.match(name)
    if not m:
        return None
    dt = p_to_float(m.group("dt"))
    steps = int(m.group("steps"))
    gap = float(m.group("gap"))
    coh = m.group("coh")
    cmin_s = m.group("cmin")
    cmin = p_to_float(cmin_s) if cmin_s else np.nan
    return dict(dt=dt, steps=steps, gap_width_deg=gap, coh_mode=coh, coherence_min=cmin, T_total=dt * steps)

def wrap_pi(x: np.ndarray) -> np.ndarray:
    return (x + np.pi) % (2 * np.pi) - np.pi

def nearest_ray_distance_rad(theta: np.ndarray, n_rays: int = 6) -> np.ndarray:
    # rays at k*(2π/n)
    spacing = 2 * np.pi / n_rays
    k = np.round(theta / spacing)
    ray = k * spacing
    return np.abs(wrap_pi(theta - ray))

def summarize_event_alignment(events_df: pd.DataFrame) -> pd.DataFrame:
    # Use Phi_coll as an angle proxy (already logged per emit).
    th = events_df["Phi_coll"].astype(float).to_numpy()
    dist = nearest_ray_distance_rad(th, n_rays=6) * 180.0 / np.pi  # degrees

    # per-channel stats
    out_rows = []
    for ch, g in events_df.assign(dist_deg=dist).groupby("channel"):
        d = g["dist_deg"].to_numpy()
        if d.size == 0:
            continue
        out_rows.append({
            "channel": int(ch),
            "n_events": int(d.size),
            "dist_mean": float(np.mean(d)),
            "dist_median": float(np.median(d)),
            "frac_le_2deg": float(np.mean(d <= 2.0)),
            "frac_le_5deg": float(np.mean(d <= 5.0)),
            "frac_le_10deg": float(np.mean(d <= 10.0)),
            "frac_le_15deg": float(np.mean(d <= 15.0)),
            "frac_le_30deg": float(np.mean(d <= 30.0)),
        })
    return pd.DataFrame(out_rows)

summary_rows = []
ray_rows = []

folders = sorted([p for p in ROOT.iterdir() if p.is_dir() and p.name != "_aggregated"])
if not folders:
    raise SystemExit(f"[ERR] No folders found under {ROOT}")

for fold in folders:
    meta = parse_folder(fold.name)
    if meta is None:
        continue

    sum_path = fold / "summary.csv"
    if not sum_path.exists():
        print(f"[WARN] missing summary.csv in {fold}")
        continue

    # summary.csv is per-seed; read robustly (avoid dtype warnings)
    df_sum = pd.read_csv(sum_path, low_memory=False)
    for k, v in meta.items():
        df_sum[k] = v
    df_sum["run_folder"] = fold.name
    summary_rows.append(df_sum)

    # aggregate events from events_seed*.csv
    event_files = sorted(fold.glob("events_seed*.csv"))
    if not event_files:
        print(f"[WARN] no events_seed*.csv in {fold}")
        continue

    ev_all = []
    for f in event_files:
        try:
            ev = pd.read_csv(f, low_memory=False)
            # only "emit" events (that’s what your files are anyway, but keep it safe)
            if "event_type" in ev.columns:
                ev = ev[ev["event_type"].astype(str) == "emit"]
            ev_all.append(ev)
        except Exception as e:
            print(f"[WARN] failed reading {f.name}: {e}")

    if not ev_all:
        continue

    ev_all = pd.concat(ev_all, ignore_index=True)
    ray = summarize_event_alignment(ev_all)
    if ray.empty:
        continue

    for k, v in meta.items():
        ray[k] = v
    ray["run_folder"] = fold.name

    # carry through coherence flags explicitly for plotting
    ray["coh_mode"] = meta["coh_mode"]
    ray["coherence_min"] = meta["coherence_min"]
    ray_rows.append(ray)

# write aggregated outputs
if summary_rows:
    summary_all = pd.concat(summary_rows, ignore_index=True)
    summary_all.to_csv(AGG / "summary_all.csv", index=False)
    print(f"[OK] wrote {AGG/'summary_all.csv'} rows={len(summary_all)}")
else:
    print("[ERR] no summary rows collected")

if ray_rows:
    ray_all = pd.concat(ray_rows, ignore_index=True)
    ray_all.to_csv(AGG / "ray_event_alignment_all.csv", index=False)
    print(f"[OK] wrote {AGG/'ray_event_alignment_all.csv'} rows={len(ray_all)}")
else:
    print("[WARN] no ray alignment rows collected (no events?)")
