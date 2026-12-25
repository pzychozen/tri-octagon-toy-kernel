import glob
import pandas as pd
import numpy as np
import matplotlib.pyplot as plt

THETA = 0.8

def find_series_csv(outdir: str) -> str:
    hits = glob.glob(outdir + "/*_series.csv")
    if not hits:
        raise FileNotFoundError(f"No *_series.csv found in {outdir}")
    if len(hits) > 1:
        # pick the newest
        hits.sort(key=lambda p: (p.count("_"), p), reverse=True)
    return hits[0]

def load_series(path: str) -> pd.DataFrame:
    df = pd.read_csv(path)

    # Common column name variants (your scripts may differ slightly)
    candidates_t = ["t", "time", "time_s", "t_sim"]
    candidates_v = ["v_rec", "vrec", "v_rec_total", "v_rec_combined"]

    tcol = next((c for c in candidates_t if c in df.columns), None)
    vcol = next((c for c in candidates_v if c in df.columns), None)

    if tcol is None:
        # If there is no explicit time column, use index as steps
        df["t"] = np.arange(len(df), dtype=float)
        tcol = "t"

    if vcol is None:
        raise KeyError(
            f"Could not find v_rec column in {path}. "
            f"Columns are: {list(df.columns)}. "
            f"Add your v_rec column name to candidates_v in the script."
        )

    df = df.rename(columns={tcol: "t", vcol: "v_rec"})
    return df[["t", "v_rec"]]

def t_last_ge_theta(df: pd.DataFrame, theta: float) -> float:
    m = np.isfinite(df["v_rec"].to_numpy()) & (df["v_rec"].to_numpy() >= theta)
    if not np.any(m):
        return float("nan")
    return float(df.loc[m, "t"].iloc[-1])

def main():
    sub_csv = find_series_csv("vrec_ts_subcritical")
    crit_csv = find_series_csv("vrec_ts_critical")

    sub = load_series(sub_csv)
    crit = load_series(crit_csv)

    t_last_sub = t_last_ge_theta(sub, THETA)
    t_last_crit = t_last_ge_theta(crit, THETA)

    plt.figure(figsize=(9, 4.8))
    plt.plot(sub["t"], sub["v_rec"], label=f"subcritical g=0.664 (t_last={t_last_sub:.3g})")
    plt.plot(crit["t"], crit["v_rec"], label=f"near-critical g=0.667 (t_last={t_last_crit:.3g})")

    plt.axhline(THETA, linestyle="--", linewidth=1, label=r"threshold $\theta=0.8$")

    # Shade plasticity windows (finite only)
    if np.isfinite(t_last_sub):
        plt.axvspan(0, t_last_sub, alpha=0.12)
    if np.isfinite(t_last_crit):
        plt.axvspan(0, t_last_crit, alpha=0.12)

    plt.xlabel("t")
    plt.ylabel(r"$v_{\mathrm{rec}}(t)$")
    plt.title(r"Plasticity window diagnostic: $t_{\mathrm{plastic}}(\theta)=\max\{t\mid v_{\mathrm{rec}}(t)\geq\theta\}$")
    plt.legend(loc="best")
    plt.tight_layout()
    plt.savefig("fig_vrec_timeseries_threshold.pdf")
    print("[ok] wrote fig_vrec_timeseries_threshold.pdf")

if __name__ == "__main__":
    main()
