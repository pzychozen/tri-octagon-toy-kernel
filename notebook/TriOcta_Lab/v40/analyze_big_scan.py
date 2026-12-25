# analyze_big_scan.py
#--- Analyze a big parameter scan CSV for stability and tradeoffs.
import os
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

CSV_PATH = "outputs/wide_scan_triocta_big.csv"  # <-- change to your filename
OUT_DIR = "outputs/scan_analysis"
os.makedirs(OUT_DIR, exist_ok=True)

# ---------- helpers ----------
def first_existing(df, cols):
    for c in cols:
        if c in df.columns:
            return c
    return None

def stable_mask(df):
    # use flags if present; default missing flags = 0
    return (
        (df.get("has_nan", 0) == 0) &
        (df.get("omega_blowup", 0) == 0) &
        (df.get("kappa_runaway", 0) == 0) &
        (df.get("z_runaway", 0) == 0)
    )

def log_bins(vmin, vmax, n=40):
    vmin = max(float(vmin), 1e-12)
    vmax = max(float(vmax), vmin * 1.0001)
    return np.logspace(np.log10(vmin), np.log10(vmax), n)

def lin_bins(vmin, vmax, n=40):
    return np.linspace(float(vmin), float(vmax), n)

def frac_stable_heatmap(df, xcol, ycol, xlog=True, ylog=False, nx=50, ny=50, title=""):
    # build bins
    if xlog:
        xbins = log_bins(df[xcol].min(), df[xcol].max(), nx)
    else:
        xbins = lin_bins(df[xcol].min(), df[xcol].max(), nx)

    if ylog:
        ybins = log_bins(df[ycol].min(), df[ycol].max(), ny)
    else:
        ybins = lin_bins(df[ycol].min(), df[ycol].max(), ny)

    xv = df[xcol].to_numpy()
    yv = df[ycol].to_numpy()
    sv = stable_mask(df).to_numpy().astype(float)

    xi = np.digitize(xv, xbins) - 1
    yi = np.digitize(yv, ybins) - 1

    Hs = np.zeros((len(ybins)-1, len(xbins)-1), dtype=float)
    Hn = np.zeros_like(Hs)

    ok = (xi>=0)&(xi<Hs.shape[1])&(yi>=0)&(yi<Hs.shape[0])
    for a, b, s in zip(xi[ok], yi[ok], sv[ok]):
        Hs[b, a] += s
        Hn[b, a] += 1

    frac = np.divide(Hs, Hn, out=np.full_like(Hs, np.nan), where=Hn>0)

    plt.figure()
    plt.imshow(
        frac, origin="lower", aspect="auto",
        extent=[xbins[0], xbins[-1], ybins[0], ybins[-1]]
    )
    if xlog: plt.xscale("log")
    if ylog: plt.yscale("log")
    plt.colorbar(label="fraction stable")
    plt.xlabel(xcol); plt.ylabel(ycol)
    plt.title(title or f"Stable fraction heatmap: {xcol} vs {ycol}")
    out = os.path.join(OUT_DIR, f"heatmap_frac_stable__{xcol}__{ycol}.png")
    plt.savefig(out, dpi=200, bbox_inches="tight")
    plt.close()
    return out

def tradeoff_curve_max_y_given_x(df, xcol, ycol, xlog=True, nbins=30, title=""):
    d = df[stable_mask(df)].copy()
    d = d[np.isfinite(d[xcol]) & np.isfinite(d[ycol])]

    if len(d) == 0:
        return None

    if xlog:
        xbins = log_bins(d[xcol].min(), d[xcol].max(), nbins)
        centers = [np.sqrt(xbins[i]*xbins[i+1]) for i in range(len(xbins)-1)]
    else:
        xbins = lin_bins(d[xcol].min(), d[xcol].max(), nbins)
        centers = [(xbins[i]+xbins[i+1])/2 for i in range(len(xbins)-1)]

    bin_idx = np.digitize(d[xcol].to_numpy(), xbins) - 1
    maxy = np.full(len(centers), np.nan)

    for i in range(len(centers)):
        sel = (bin_idx == i)
        if np.any(sel):
            maxy[i] = np.nanmax(d.loc[sel, ycol].to_numpy())

    curve = pd.DataFrame({f"{xcol}_center": centers, f"max_stable_{ycol}": maxy})
    curve = curve.dropna()

    plt.figure()
    plt.plot(curve[f"{xcol}_center"], curve[f"max_stable_{ycol}"], marker="o")
    if xlog: plt.xscale("log")
    plt.xlabel(xcol)
    plt.ylabel(f"max stable {ycol}")
    plt.title(title or f"Tradeoff: max stable {ycol} vs {xcol}")
    out = os.path.join(OUT_DIR, f"tradeoff_max_{ycol}_vs_{xcol}.png")
    plt.savefig(out, dpi=200, bbox_inches="tight")
    plt.close()

    csv_out = os.path.join(OUT_DIR, f"tradeoff_max_{ycol}_vs_{xcol}.csv")
    curve.to_csv(csv_out, index=False)
    return out, csv_out

def export_edge_of_chaos(df, eps_col, g_col, k3_col, vcol, top_n=200):
    d = df[stable_mask(df)].copy()
    if vcol is None or vcol not in d.columns:
        print("No v_rec column found; skipping edge-of-chaos export.")
        return None
    d = d[np.isfinite(d[vcol])]
    d = d.sort_values(vcol, ascending=False).head(top_n)

    cols = [c for c in ["run_id","seed","params_hash", vcol, eps_col, g_col, k3_col, "dt", "n_steps_completed"]
            if c and c in d.columns]

    out = os.path.join(OUT_DIR, "edge_of_chaos_candidates_top.csv")
    d[cols].to_csv(out, index=False)
    return out

# ---------- load ----------
df = pd.read_csv(CSV_PATH)

eps = first_existing(df, ["eps", "epsilon"])
g   = first_existing(df, ["g", "g_cpl", "coupling_g"])
k3  = first_existing(df, ["k3_scale", "k3", "k3_well_scale"])
vcol = first_existing(df, ["vrec_mean", "v_rec_mean", "vrec_max", "v_rec_max"])

print("Loaded:", CSV_PATH)
print("Rows:", len(df), "Cols:", len(df.columns))
print("Detected columns:", {"eps": eps, "g": g, "k3_scale": k3, "v_rec": vcol})
print("Stable runs:", int(stable_mask(df).sum()), "/", len(df))

assert eps and g and k3, "Could not find eps/g/k3_scale columns. Check column names."

# ---------- A) heatmaps ----------
p1 = frac_stable_heatmap(df, eps, g, xlog=True, ylog=False, nx=60, ny=60,
                         title="Stable fraction: eps vs g")
print("Saved:", p1)

p2 = frac_stable_heatmap(df, eps, k3, xlog=True, ylog=False, nx=60, ny=60,
                         title="Stable fraction: eps vs k3_scale")
print("Saved:", p2)

# ---------- C) tradeoff curves ----------
t1 = tradeoff_curve_max_y_given_x(df, eps, g, xlog=True, nbins=35,
                                  title="Tradeoff: max stable g vs eps")
print("Saved:", t1)

t2 = tradeoff_curve_max_y_given_x(df, eps, k3, xlog=True, nbins=35,
                                  title="Tradeoff: max stable k3_scale vs eps")
print("Saved:", t2)

# ---------- B) edge-of-chaos export ----------
edge_csv = export_edge_of_chaos(df, eps, g, k3, vcol, top_n=250)
print("Edge-of-chaos candidates:", edge_csv)

print("\nDone. Outputs in:", OUT_DIR)
