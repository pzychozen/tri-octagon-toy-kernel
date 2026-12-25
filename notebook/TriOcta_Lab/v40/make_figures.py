import argparse
import re
from pathlib import Path

import numpy as np
import pandas as pd
import matplotlib.pyplot as plt


# ----------------------------
# Utilities
# ----------------------------

def ensure_dir(p: Path) -> None:
    p.mkdir(parents=True, exist_ok=True)

def _maybe_read_csv(path: Path) -> pd.DataFrame | None:
    try:
        return pd.read_csv(path)
    except Exception as e:
        print(f"[WARN] Failed reading {path}: {e}")
        return None

def load_across_lambda(root: Path, filename_glob: str) -> pd.DataFrame:
    """Loads CSVs matching root/lambda_*/<filename_glob> and concatenates them."""
    paths = sorted(root.glob(f"lambda_*/{filename_glob}"))
    dfs = []
    for p in paths:
        df = _maybe_read_csv(p)
        if df is None or len(df) == 0:
            continue
        df["__source_file"] = str(p)
        m = re.search(r"lambda_([0-9]+\.[0-9]+)", p.as_posix())
        if m and "lambda_phase" not in df.columns:
            df["lambda_phase"] = float(m.group(1))
        dfs.append(df)
    if not dfs:
        return pd.DataFrame()
    return pd.concat(dfs, ignore_index=True)

def load_seed_files(root: Path, filename_template: str, seed: int) -> pd.DataFrame:
    """Loads root/lambda_*/<filename_template> containing seed{seed}."""
    paths = sorted([p for p in root.glob(f"lambda_*/{filename_template}") if f"seed{seed}" in p.name])
    dfs = []
    for p in paths:
        df = _maybe_read_csv(p)
        if df is None or len(df) == 0:
            continue
        df["__source_file"] = str(p)
        m = re.search(r"lambda_([0-9]+\.[0-9]+)", p.as_posix())
        if m and "lambda_phase" not in df.columns:
            df["lambda_phase"] = float(m.group(1))
        dfs.append(df)
    if not dfs:
        return pd.DataFrame()
    return pd.concat(dfs, ignore_index=True)

def pick_first_existing(df: pd.DataFrame, candidates: list[str]) -> str | None:
    for c in candidates:
        if c in df.columns:
            return c
    return None

def find_class_col(df: pd.DataFrame) -> str | None:
    """Heuristic: find a trajectory/run class column."""
    # strongest known
    for c in ["traj_class", "trajectory_class", "run_class", "class", "status", "outcome"]:
        if c in df.columns:
            return c
    # heuristic by name content
    for c in df.columns:
        cl = c.lower()
        if "traj" in cl and "class" in cl:
            return c
        if cl.endswith("class"):
            return c
    return None

def find_xcol(df: pd.DataFrame) -> str | None:
    """Prefer g; otherwise lambda_phase; otherwise eps; otherwise anything numeric-like."""
    for c in ["g", "g_val", "coupling", "lambda_phase", "eps", "epsilon"]:
        if c in df.columns:
            return c
    # fallback: any column that looks numeric and not obviously an id
    ignore = {"seed", "seed_id", "entity_id", "channel", "traj_class", "__source_file"}
    for c in df.columns:
        if c in ignore:
            continue
        s = pd.to_numeric(df[c], errors="coerce")
        if np.isfinite(s).sum() > 10:
            return c
    return None

def safe_series(x):
    """Ensure we get a 1D Series even if df[col] returns a DataFrame due to duplicate columns."""
    if isinstance(x, pd.DataFrame):
        return x.iloc[:, 0]
    return x

def safe_numeric(x):
    """Coerce to numeric Series; works if x is Series or DataFrame (duplicate col)."""
    x = safe_series(x)
    return pd.to_numeric(x, errors="coerce")

def savefig(path: Path) -> None:
    plt.tight_layout()
    plt.savefig(path, bbox_inches="tight")
    plt.close()

def write_schema_report(outpath: Path, named_dfs: list[tuple[str, pd.DataFrame]]) -> None:
    lines = []
    for name, df in named_dfs:
        lines.append(f"[{name}] rows={len(df)} cols={len(df.columns)}")
        cols = list(df.columns)
        if cols:
            lines.append(", ".join(cols))
        else:
            lines.append("(no columns)")
        lines.append("")
    outpath.write_text("\n".join(lines), encoding="utf-8")


# ----------------------------
# Figures
# ----------------------------

def fig_exit_time_vs_param(summary: pd.DataFrame, outdir: Path) -> None:
    """Scatter exit_time vs parameter (g if present, else lambda_phase, else eps)."""
    if summary.empty:
        print("[SKIP] exit_time_vs_param: summary empty.")
        return

    xcol = find_xcol(summary)
    if xcol is None:
        print("[SKIP] exit_time_vs_param: no usable x column.")
        return

    exitcol = pick_first_existing(summary, ["exit_step", "t_exit", "exit_t", "fail_step", "time_to_failure", "t_fail"])
    stepscol = pick_first_existing(summary, ["steps", "n_steps", "T"])

    df = summary.copy()
    df[xcol] = safe_numeric(df[xcol])

    if exitcol is not None:
        df["exit_time"] = safe_numeric(df[exitcol])
    elif stepscol is not None:
        df["exit_time"] = safe_numeric(df[stepscol])
    else:
        print("[SKIP] exit_time_vs_param: no exit_step and no steps column.")
        return

    df = df[np.isfinite(df[xcol]) & np.isfinite(df["exit_time"])]
    if df.empty:
        print("[SKIP] exit_time_vs_param: no finite points.")
        return

    plt.figure()
    plt.scatter(df[xcol], df["exit_time"], s=10, alpha=0.6)
    plt.xlabel(xcol)
    plt.ylabel("exit_time (steps)")
    plt.title("Exit time vs parameter")
    savefig(outdir / "exit_time_vs_param.pdf")

def fig_exit_time_distribution_by_param(summary: pd.DataFrame, outdir: Path) -> None:
    """Boxplot of exit_time grouped by parameter (g if present, else lambda_phase, else eps)."""
    if summary.empty:
        print("[SKIP] exit_time_distribution_by_param: summary empty.")
        return

    xcol = find_xcol(summary)
    if xcol is None:
        print("[SKIP] exit_time_distribution_by_param: no usable x column.")
        return

    exitcol = pick_first_existing(summary, ["exit_step", "t_exit", "exit_t", "fail_step", "time_to_failure", "t_fail"])
    stepscol = pick_first_existing(summary, ["steps", "n_steps", "T"])

    df = summary.copy()
    df[xcol] = safe_numeric(df[xcol])

    if exitcol is not None:
        df["exit_time"] = safe_numeric(df[exitcol])
    elif stepscol is not None:
        df["exit_time"] = safe_numeric(df[stepscol])
    else:
        print("[SKIP] exit_time_distribution_by_param: no exit_step and no steps column.")
        return

    df = df[np.isfinite(df[xcol]) & np.isfinite(df["exit_time"])]
    if df.empty:
        print("[SKIP] exit_time_distribution_by_param: no finite points.")
        return

    # Group by xcol (sorted)
    groups, labels = [], []
    for xval, gdf in df.groupby(xcol):
        groups.append(gdf["exit_time"].values)
        labels.append(f"{xval:.4g}" if isinstance(xval, (int, float, np.floating)) else str(xval))

    if len(groups) < 2:
        print("[SKIP] exit_time_distribution_by_param: not enough groups.")
        return

    plt.figure()
    # Matplotlib renamed labels -> tick_labels; keep backward compatible:
    try:
        plt.boxplot(groups, tick_labels=labels, showfliers=False)
    except TypeError:
        plt.boxplot(groups, labels=labels, showfliers=False)

    plt.xticks(rotation=45, ha="right")
    plt.xlabel(xcol)
    plt.ylabel("exit_time (steps)")
    plt.title("Exit-time distribution by parameter")
    savefig(outdir / "exit_time_distribution_by_param.pdf")

def fig_class_fractions(df_in: pd.DataFrame, outdir: Path, tag: str) -> None:
    """Stacked fractions of class vs parameter. tag used in filename."""
    if df_in.empty:
        print(f"[SKIP] class_fractions ({tag}): input empty.")
        return

    xcol = find_xcol(df_in)
    classcol = find_class_col(df_in)
    if xcol is None or classcol is None:
        print(f"[SKIP] class_fractions ({tag}): missing xcol or classcol.")
        return

    df = df_in.copy()
    df[xcol] = safe_numeric(df[xcol])
    df = df[np.isfinite(df[xcol])]
    if df.empty:
        print(f"[SKIP] class_fractions ({tag}): no finite x.")
        return

    counts = df.groupby([xcol, classcol]).size().unstack(fill_value=0).sort_index()
    fracs = counts.div(counts.sum(axis=1), axis=0)

    plt.figure()
    bottoms = np.zeros(len(fracs))
    x = np.arange(len(fracs))
    for cls in fracs.columns:
        vals = fracs[cls].values
        plt.bar(x, vals, bottom=bottoms, label=str(cls))
        bottoms += vals

    plt.xticks(x, [f"{v:.4g}" for v in fracs.index], rotation=45, ha="right")
    plt.ylabel("fraction")
    plt.xlabel(xcol)
    plt.title(f"Class fractions vs {xcol}")
    plt.legend(frameon=False)
    savefig(outdir / f"class_fractions_{tag}_vs_{xcol}.pdf")

def fig_theta_span_vs_param(seedtraj: pd.DataFrame, outdir: Path) -> None:
    if seedtraj.empty:
        print("[SKIP] theta_span_vs_param: seed_trajectories empty.")
        return

    xcol = find_xcol(seedtraj)
    thetacol = pick_first_existing(seedtraj, ["theta_unwrapped_span", "theta_span_unwrapped", "theta_span"])
    if xcol is None or thetacol is None:
        print("[SKIP] theta_span_vs_param: missing xcol or theta_unwrapped_span.")
        return

    df = seedtraj.copy()
    df[xcol] = safe_numeric(df[xcol])
    df[thetacol] = safe_numeric(df[thetacol])
    df = df[np.isfinite(df[xcol]) & np.isfinite(df[thetacol])]
    if df.empty:
        print("[SKIP] theta_span_vs_param: no finite points.")
        return

    plt.figure()
    plt.scatter(df[xcol], df[thetacol], s=12, alpha=0.6)
    plt.xlabel(xcol)
    plt.ylabel(thetacol)
    plt.title("Phase unwrapped span vs parameter")
    savefig(outdir / "theta_unwrapped_span_vs_param.pdf")

def fig_phase_instability_vs_param(seedtraj: pd.DataFrame, outdir: Path) -> None:
    if seedtraj.empty:
        print("[SKIP] phase_instability_vs_param: seed_trajectories empty.")
        return

    xcol = find_xcol(seedtraj)
    thetacol = pick_first_existing(seedtraj, ["theta_unwrapped_span", "theta_span_unwrapped", "theta_span"])
    stepscol = pick_first_existing(seedtraj, ["steps", "n_samples", "n_steps", "T"])
    if xcol is None or thetacol is None or stepscol is None:
        print("[SKIP] phase_instability_vs_param: missing x/theta/steps.")
        return

    df = seedtraj.copy()
    df[xcol] = safe_numeric(df[xcol])
    df[thetacol] = safe_numeric(df[thetacol])
    df[stepscol] = safe_numeric(df[stepscol])

    df = df[np.isfinite(df[xcol]) & np.isfinite(df[thetacol]) & np.isfinite(df[stepscol]) & (df[stepscol] > 0)]
    if df.empty:
        print("[SKIP] phase_instability_vs_param: no finite points.")
        return

    df["phase_instability"] = df[thetacol] / df[stepscol]

    plt.figure()
    plt.scatter(df[xcol], df["phase_instability"], s=12, alpha=0.6)
    plt.xlabel(xcol)
    plt.ylabel(f"{thetacol} / {stepscol}")
    plt.title("Phase instability proxy vs parameter")
    savefig(outdir / "phase_instability_vs_param.pdf")

def fig_dist_to_ray_vs_theta_span(seedtraj: pd.DataFrame, outdir: Path) -> None:
    if seedtraj.empty:
        print("[SKIP] dist_to_ray_vs_theta_span: seed_trajectories empty.")
        return
    distcol = pick_first_existing(seedtraj, ["dist_to_ray_deg", "dist_to_ray", "dist_deg"])
    thetacol = pick_first_existing(seedtraj, ["theta_unwrapped_span", "theta_span_unwrapped", "theta_span"])
    if distcol is None or thetacol is None:
        print("[SKIP] dist_to_ray_vs_theta_span: missing dist/theta.")
        return

    df = seedtraj.copy()
    df[distcol] = safe_numeric(df[distcol])
    df[thetacol] = safe_numeric(df[thetacol])
    df = df[np.isfinite(df[distcol]) & np.isfinite(df[thetacol])]
    if df.empty:
        print("[SKIP] dist_to_ray_vs_theta_span: no finite points.")
        return

    plt.figure()
    plt.scatter(df[distcol], df[thetacol], s=12, alpha=0.6)
    plt.xlabel(distcol)
    plt.ylabel(thetacol)
    plt.title("Fragmentation proxy: dist-to-ray vs phase span")
    savefig(outdir / "dist_to_ray_vs_theta_span.pdf")

def fig_warning_vs_exit(events: pd.DataFrame, outdir: Path) -> None:
    """
    Attempts to produce warning_vs_exit.pdf.
    - If explicit warn/exit columns exist, uses them.
    - Else attempts event-label parsing with broad patterns.
    - If no pairs found, skips cleanly.
    """
    if events.empty:
        print("[SKIP] warning_vs_exit: events empty.")
        return

    seedcol = pick_first_existing(events, ["seed", "seed_id"])
    if seedcol is None:
        print("[SKIP] warning_vs_exit: no seed column.")
        return

    # explicit columns
    warncol = pick_first_existing(events, ["warn_step", "warning_step", "t_warn", "curv_warn_step", "phase_warn_step"])
    exitcol = pick_first_existing(events, ["exit_step", "failure_step", "t_exit", "t_fail", "nan_step", "diverge_step"])
    if warncol and exitcol:
        df = events[[seedcol, warncol, exitcol]].copy()
        df[warncol] = safe_numeric(df[warncol])
        df[exitcol] = safe_numeric(df[exitcol])
        df = df[np.isfinite(df[warncol]) & np.isfinite(df[exitcol])]
        if df.empty:
            print("[SKIP] warning_vs_exit: explicit warn/exit cols exist but no finite pairs.")
            return
        x = df[warncol].values
        y = df[exitcol].values
    else:
        # parse from event log
        typecol = pick_first_existing(events, ["event", "event_type", "kind", "label", "name"])
        stepcol = pick_first_existing(events, ["step", "t", "time", "event_step"])
        if typecol is None or stepcol is None:
            print("[SKIP] warning_vs_exit: cannot parse (missing type/step columns).")
            return

        ev = events.copy()
        ev[stepcol] = safe_numeric(ev[stepcol])
        ev["__type"] = ev[typecol].astype(str).str.lower()

        warn_pat = r"warn|warning|curv|curvature|phase_warn|preexit|early"
        exit_pat = r"exit|fail|failure|diverge|nan|stop|terminate|blow"

        warn = ev[ev["__type"].str.contains(warn_pat, regex=True, na=False)].groupby(seedcol)[stepcol].min()
        ex = ev[ev["__type"].str.contains(exit_pat, regex=True, na=False)].groupby(seedcol)[stepcol].min()

        df = pd.concat([warn.rename("warn_step"), ex.rename("exit_step")], axis=1).reset_index()
        df["warn_step"] = safe_numeric(df["warn_step"])
        df["exit_step"] = safe_numeric(df["exit_step"])
        df = df[np.isfinite(df["warn_step"]) & np.isfinite(df["exit_step"])]

        if df.empty:
            print("[SKIP] warning_vs_exit: no warn/exit pairs found (event labels may differ).")
            return
        x = df["warn_step"].values
        y = df["exit_step"].values

    plt.figure()
    plt.scatter(x, y, s=14, alpha=0.7)
    lo = float(min(np.nanmin(x), np.nanmin(y)))
    hi = float(max(np.nanmax(x), np.nanmax(y)))
    plt.plot([lo, hi], [lo, hi], linewidth=1)
    plt.xlabel("warning step")
    plt.ylabel("exit step")
    plt.title("Warning vs exit ordering")
    savefig(outdir / "warning_vs_exit.pdf")

def fig_seed_perstep(perstep: pd.DataFrame, outdir: Path, seed: int) -> None:
    """Single-seed illustrative time series + curvature. Never crashes."""
    if perstep.empty:
        print(f"[SKIP] seed{seed}_perstep: perstep empty.")
        return

    # time column
    tcol = pick_first_existing(perstep, ["step", "t", "time"])
    if tcol is None:
        perstep = perstep.reset_index().rename(columns={"index": "step"})
        tcol = "step"

    # signal preference list (only used if present)
    preferred = ["Phi_coll", "kappa", "J_eff", "S_mag"]
    dcol = None
    for c in preferred:
        if c in perstep.columns:
            dcol = c
            break


    # fallback: any column with numeric content (excluding metadata and time)
    if dcol is None:
        ignore = {"seed","seed_id","lambda_phase","eps","g","dt","steps","__source_file", tcol}
        best = None
        best_count = 0
        for c in perstep.columns:
            if c in ignore:
                continue
            s = pd.to_numeric(perstep[c], errors="coerce")
            cnt = int(np.isfinite(s).sum())
            if cnt > best_count:
                best = c
                best_count = cnt
        dcol = best

    if dcol is None or dcol == tcol:
        print(f"[SKIP] seed{seed}_perstep: no usable numeric signal column.")
        return

    x = safe_numeric(perstep[tcol]).values
    y = safe_numeric(perstep[dcol]).values
    ok = np.isfinite(x) & np.isfinite(y)
    x, y = x[ok], y[ok]
    if len(x) < 3:
        print(f"[SKIP] seed{seed}_perstep: not enough finite points.")
        return

    plt.figure()
    plt.plot(x, y, linewidth=1)
    plt.xlabel(tcol)
    plt.ylabel(dcol)
    plt.title(f"Seed {seed}: {dcol} over time (illustrative)")
    savefig(outdir / f"seed{seed}_{dcol}_timeseries.pdf")

    # curvature (second difference)
    cc = np.full_like(y, np.nan, dtype=float)
    cc[1:-1] = y[2:] - 2*y[1:-1] + y[:-2]
    plt.figure()
    plt.plot(x, cc, linewidth=1)
    plt.xlabel(tcol)
    plt.ylabel("second_difference")
    plt.title(f"Seed {seed}: curvature of {dcol} (illustrative)")
    savefig(outdir / f"seed{seed}_{dcol}_curvature.pdf")


# ----------------------------
# Main
# ----------------------------

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=str, required=True, help="Path to outputs_patch39_unified")
    ap.add_argument("--seed", type=int, default=24, help="Seed id for optional illustrative per-step plots")
    args = ap.parse_args()

    root = Path(args.root)
    if not root.exists():
        raise SystemExit(f"Root not found: {root}")

    outdir = root / "paper_figures"
    ensure_dir(outdir)

    # Load aggregate tables
    summary = load_across_lambda(root, "summary.csv")
    seedtraj = load_across_lambda(root, "seed_trajectories_seed*.csv")

    events_seed = load_seed_files(root, "events_seed*.csv", args.seed)
    perstep_seed = load_seed_files(root, "perstep_seed*.csv", args.seed)

    # Save aggregated CSVs for inspection
    if not summary.empty:
        summary.to_csv(outdir / "_agg_summary.csv", index=False)
    if not seedtraj.empty:
        seedtraj.to_csv(outdir / "_agg_seed_trajectories.csv", index=False)

    # Schema report (no guessing needed after this)
    write_schema_report(outdir / "_schema_report.txt", [
        ("summary", summary),
        ("seed_trajectories", seedtraj),
        (f"events_seed{args.seed}", events_seed),
        (f"perstep_seed{args.seed}", perstep_seed),
    ])
    print(f"[OK] wrote {outdir / '_schema_report.txt'}")

    # Figures
    fig_exit_time_vs_param(summary, outdir)
    fig_exit_time_distribution_by_param(summary, outdir)

    # class fractions: try seedtraj first (most likely to contain class), else fallback to summary
    if not seedtraj.empty and find_class_col(seedtraj) is not None:
        fig_class_fractions(seedtraj, outdir, tag="from_seedtraj")

    fig_theta_span_vs_param(seedtraj, outdir)
    fig_phase_instability_vs_param(seedtraj, outdir)
    fig_dist_to_ray_vs_theta_span(seedtraj, outdir)

    #fig_warning_vs_exit(events_seed, outdir)
    fig_seed_perstep(perstep_seed, outdir, args.seed)

    print(f"[DONE] Figures saved in: {outdir}")
    print("[INFO] If something skipped, open _schema_report.txt to see exactly what columns exist.")


if __name__ == "__main__":
    main()
