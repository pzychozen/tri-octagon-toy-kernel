"""Read-only observers on completed TriOcta Lab records. No model steps."""
import csv
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re

import numpy as np
from v40.dual_tetra_mapper import DualTetraConfig, dual_tetra_vertices
from v40.rsb_model import RSBModel, RSBParams

ROOT = Path(__file__).resolve().parent
TETRA = DualTetraConfig()
A, B = dual_tetra_vertices(TETRA)
BASIS = np.pi / (3*TETRA.scale) * np.array([[0, 1, -1], np.array([2, -1, -1])/np.sqrt(3)])
PHASE = A[1:] @ BASIS.T
REFERENCE = 550.


def source(runs, name):
    """Resolve and pin completed shared states inside the lab's run directory."""
    runs = runs.resolve()
    candidates = sorted(runs.iterdir(), reverse=True) if name == "latest" else [runs/name]
    for folder in candidates:
        if not re.fullmatch(r"\d{8}-\d{6}-[0-9a-f]{6}", folder.name):
            continue
        if folder.resolve().parent != runs or folder.is_symlink():
            continue
        try:
            if (folder/"status.txt").read_text(encoding="ascii") != "complete":
                continue
            if json.loads((folder/"config.json").read_text(encoding="utf8"))["key"] == "live":
                return folder
        except (OSError, ValueError, KeyError):
            continue
    raise ValueError("Select a completed shared state in this lab.")


@lru_cache(maxsize=1)
def spectrum():
    # CIE (2019), DOI 10.25039/CIE.DS.xvudnb9b, CC BY-SA 4.0. See OBSERVATIONS.md.
    path = ROOT/"data"/"CIE_xyz_1931_2deg.csv"
    if hashlib.sha256(path.read_bytes()).hexdigest() != "fa663e3535a7e0763a745993a1f0a192eb0275ac46ad2d1befd7626841e713c1":
        raise ValueError("CIE observer data failed its integrity check.")
    data = np.loadtxt(path, delimiter=",")
    nm = data[:, 0]
    weights = (REFERENCE/nm)**5 / np.expm1(1.438776877e7/(5800*nm))
    xyz = weights[:, None] * data[:, 1:]
    return nm, xyz / xyz[:, 1].sum()


@lru_cache(maxsize=1)
def optics():
    nm, xyz = spectrum()
    # Interpolation for images only. Numerical readouts use all 471 wavelengths.
    delay = np.arange(2001) / 100
    integral = np.exp(-1j * delay[:, None] * (REFERENCE/nm)) @ xyz
    return dict(vertices=A.tolist(), phase=PHASE.tolist(), nm=nm.tolist(), xyz=xyz.tolist(),
                lookup=np.column_stack((integral.real, integral.imag)).tolist())


def fields(x, offset):
    """(A, B) intensities at 550 nm and the two broadband XYZ triplets."""
    nm, xyz = spectrum()
    phase = np.outer([offset, -offset], PHASE[:, 0])
    mono = abs(x @ np.exp(-1j*phase.T))**2/3
    h = np.exp(-1j*phase[:, :, None]*(REFERENCE/nm))
    matrix = np.einsum("sil,sjl,lc->sijc", h, h.conj(), xyz)/3
    color = np.einsum("ni,nj,sijc->nsc", x, x.conj(), matrix).real
    return mono, color


def read_history(folder, stride=1):
    info = json.loads((folder/"result.json").read_text(encoding="utf8"))
    n = info["summary"]["finite_samples"]
    with np.load(folder/"history.npz", allow_pickle=False) as record:
        x = record["Omega"][:n:stride]
        t = record["t"][:n:stride]
    # Scale first. Squaring the raw amplitudes can overflow near the finite boundary.
    scale = abs(x).max(axis=1)
    valid = np.isfinite(scale) & (scale > 0)
    x = x[valid] / scale[valid, None]
    x /= np.linalg.norm(x, axis=1, keepdims=True)
    return np.arange(0, n, stride)[valid], t[valid], x, int((~valid).sum())


def returns(psi):
    """Split the two rows of T_chan before later RSB operators and normalization."""
    p = RSBParams()
    v, long, short = psi.transpose(1, 0, 2, 3)
    forward = np.cos(p.theta)*v + np.sin(p.theta)*long
    targets = [-np.sin(p.theta)*v + np.cos(p.theta)*long, np.exp(1j*p.phi)*short]
    actual = np.einsum("ab,nbmh->namh", RSBModel(p).T_chan, psi)
    out = {"rsb_step": np.arange(len(v))}
    def power(a):
        return np.sum(abs(a)**2, axis=(1, 2))
    for j, (key, z, rate) in enumerate(zip(("long", "short"), targets, (p.alpha_L, p.beta_S)), 1):
        feed = np.sqrt(rate)*forward
        base = power(z) + power(feed)
        cross = 2*np.sum((z.conj()*feed).real, axis=(1, 2))
        final = power(actual[:, j])
        if not np.allclose(base+cross, final, rtol=1e-12, atol=1e-13):
            raise ValueError("Return decomposition disagrees with the v4.0 channel matrix.")
        out.update({key+"_without_cross": base, key+"_cross": cross, key+"_actual": final})
    return out


def read_returns(folder):
    if not (folder/"rsb.npz").is_file():
        return None
    with np.load(folder/"rsb.npz", allow_pickle=False) as record:
        return returns(record["psi"])


def counts(ref, contrast, threshold):
    keep = abs(ref) > threshold
    visible = abs(contrast) > threshold
    same = np.signbit(ref) == np.signbit(contrast)
    return tuple(int(np.count_nonzero(mask)) for mask in
                 (keep & visible & same, keep & visible & ~same, keep & ~visible))


def persistence(params, runs=ROOT/"runs", dest=Path(".")):
    folder = source(runs, params["source"])
    samples, t, x, skipped = read_history(folder, params["stride"])
    if not len(t):
        raise ValueError("This recording has no finite nonzero optical inputs.")
    cut = params["threshold"]
    ref = 2*np.cross(x.real, x.imag).sum(axis=1)/np.sqrt(3)
    eligible = int(np.count_nonzero(abs(ref) > cut))
    print(f"Input {folder.name} · {len(t)} sampled · {skipped} undefined · {eligible} above threshold", flush=True)
    summary = []
    with (dest/"persistence.csv").open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow("offset sample t reference I_A I_B delta550 Y_A Y_B deltaY x_A y_A x_B y_B distance_xy".split())
        for offset in params["offsets"]:
            mono, color = fields(x, offset)
            y = color[:, :, 1]
            dm, dy = mono[:, 0]-mono[:, 1], y[:, 0]-y[:, 1]
            total = color.sum(axis=2, keepdims=True)
            xy = np.divide(color[:, :, :2], total, out=np.full_like(color[:, :, :2], np.nan), where=total>1e-14)
            dist = np.linalg.norm(xy[:, 0]-xy[:, 1], axis=1)
            writer.writerows(zip(np.full(len(t), offset), samples, t, ref, *mono.T, dm, *y.T, dy,
                                 *xy[:, 0].T, *xy[:, 1].T, dist, strict=True))
            good = dist[np.isfinite(dist)]
            summary.append([offset, eligible, len(t)-eligible, skipped, *counts(ref, dm, cut), *counts(ref, dy, cut),
                            np.mean(abs(dy)), np.mean(good) if len(good) else "", len(good)])
            print(f"Offset {offset:g} · {summary[-1][7]} retain sign in Y", flush=True)
    with (dest/"summary.csv").open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow("offset eligible weak_reference undefined mono_same mono_flipped mono_faded Y_same Y_flipped Y_faded mean_abs_deltaY mean_distance_xy xy_pairs".split())
        writer.writerows(summary)
    data = read_returns(folder)
    if data is not None:
        with (dest/"return_interference.csv").open("w", encoding="utf8", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(data)
            writer.writerows(zip(*data.values(), strict=True))
    plot_scan(dest, summary, eligible, cut, folder.name)


def plot_scan(dest, summary, eligible, cut, name):
    from matplotlib import pyplot as plt
    rows = np.asarray([row[:10] for row in summary], dtype=float)
    with plt.rc_context({"text.color":"#e7eef9", "xtick.color":"#b5c7d8", "ytick.color":"#d3e0ee",
                         "font.size":10, "axes.facecolor":"#101823", "figure.facecolor":"#101823"}):
        fig, axes = plt.subplots(1, 2, figsize=(10, 2.7+.38*len(rows)), sharey=True)
        for ax, title, start in zip(axes, ["550 nm intensity", "Broadband luminance Y"], (4, 7)):
            left = np.zeros(len(rows))
            for i, (label, c) in enumerate(zip(["Same sign", "Flipped", "Faded"], ["#5be2cd","#ffb372","#485c78"])):
                widths = rows[:, i+start]*100/max(1, eligible)
                ax.barh(range(len(rows)), widths, left=left, color=c, height=.62, label=label)
                left += widths
            ax.set_yticks(range(len(rows)), labels=[f"x = {v:g}" for v in rows[:,0]])
            ax.set_xlim(0,100)
            ax.set_xticks(range(0,101,25), labels=[f"{i}%" for i in range(0,101,25)])
            ax.set_title(title, loc="left", fontsize=12)
            ax.spines[:].set_visible(False)
            ax.tick_params(length=0, pad=6)
            if not eligible:
                ax.text(.5,.5,"No reference above threshold",ha="center",transform=ax.transAxes)
        axes[0].invert_yaxis()
        h = fig.get_figheight()
        fig.subplots_adjust(left=.12,right=.97,top=1-1.35/h,bottom=.86/h,wspace=.16)
        fig.text(.045,1-.39/h,"Structural persistence",size=16,weight="bold")
        fig.text(.045,1-.71/h,f"{name}    /    {eligible:,} eligible samples    /    threshold {cut:g}",color="#adc2d8")
        fig.legend(*axes[0].get_legend_handles_labels(),loc="lower center",frameon=False,ncol=3)
        fig.savefig(dest/"persistence.png", dpi=145)
        plt.close(fig)
