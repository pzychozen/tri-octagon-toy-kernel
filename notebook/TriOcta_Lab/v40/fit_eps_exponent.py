import pandas as pd
import numpy as np
import argparse

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--csv", required=True)
    ap.add_argument("--x", default="eps")
    ap.add_argument("--y", default="t_last_vrec_ge_0.8")
    args = ap.parse_args()

    df = pd.read_csv(args.csv)

    # keep finite positive rows
    x = df[args.x].to_numpy(float)
    y = df[args.y].to_numpy(float)
    m = np.isfinite(x) & np.isfinite(y) & (x > 0) & (y > 0)
    x = x[m]; y = y[m]

    lx = np.log(x)
    ly = np.log(y)

    # fit ly = b + m*lx, so p = -m
    m_slope, b_intercept = np.polyfit(lx, ly, 1)
    p = -m_slope
    yhat = m_slope * lx + b_intercept
    ss_res = np.sum((ly - yhat) ** 2)
    ss_tot = np.sum((ly - np.mean(ly)) ** 2)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")

    A = np.exp(b_intercept)

    print(f"Fit: T ≈ A * eps^(-p)")
    print(f"A = {A:.6g}")
    print(f"p = {p:.6g}")
    print(f"R^2 (log-log) = {r2:.6g}")
    print(f"n = {len(x)}")

if __name__ == "__main__":
    main()
