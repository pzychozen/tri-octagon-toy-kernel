# diagnose_bottom_lid.py
#
# Diagnostic runner for Branch 1 (diagnostic-only).
# Current version focuses on alignment diagnostics between:
#   - Z_macro (macro corridor geometry)
#   - Z_chiral (chirality embedding)
#   - Z_vec   (blended total manifold)
#
# Produces:
#  - time-series plots: dot_vec_macro, dot_chiral_macro, dot_vec_chiral, and macro_minus_chiral
#  - per-run summary CSV with finite-prefix trimming + simple regime stats
#  - per-run NPZ with key time-series (including macro_minus_chiral)
#
# Usage examples:
#   python diagnose_bottom_lid.py --seeds 1 7 24 --steps 2000 --dt 0.02 --out out_alignment
#   python diagnose_bottom_lid.py --seeds 24 --steps 5000 --dt 0.02 --g 0.667 --eps 0.003 --lam 0.02

from __future__ import annotations

import os
import csv
import argparse
from typing import Dict, Any, List

import numpy as np
import matplotlib.pyplot as plt

# Adjust these imports to match your project structure:
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel


def _ensure_dir(path: str) -> None:
    os.makedirs(path, exist_ok=True)


def _finite_prefix_mask(*arrays: np.ndarray) -> np.ndarray:
    """
    Return mask of indices where all arrays are finite.
    """
    if not arrays:
        return np.array([], dtype=bool)
    m = np.ones_like(np.asarray(arrays[0]), dtype=bool)
    for a in arrays:
        a = np.asarray(a)
        m &= np.isfinite(a)
    return m


def _trim_to_finite_prefix(t: np.ndarray, *series: np.ndarray) -> tuple[np.ndarray, tuple[np.ndarray, ...], int]:
    """
    Trim (t, series...) to the last index where all are finite.
    Returns (t_trim, series_trim_tuple, finite_last_step).
    """
    finite = _finite_prefix_mask(t, *series)
    if np.any(finite):
        finite_last = int(np.where(finite)[0][-1])
        t2 = t[:finite_last + 1]
        s2 = tuple(np.asarray(s)[:finite_last + 1] for s in series)
        return t2, s2, finite_last
    return t, tuple(series), -1


def plot_alignment_diagnostics(history: Dict[str, Any], out_png: str, title: str) -> None:
    t = np.asarray(history["t"], dtype=float)

    d_vm = np.asarray(history["dot_vec_macro"], dtype=float)       # Z_vec vs Z_macro
    d_cm = np.asarray(history["dot_chiral_macro"], dtype=float)    # Z_chiral vs Z_macro
    d_vc = np.asarray(history["dot_vec_chiral"], dtype=float)      # Z_vec vs Z_chiral
    macro_minus = d_vm - d_vc

    z = np.asarray(history["z"], dtype=float)
    kappa = np.asarray(history["kappa"], dtype=float)
    cycle = np.asarray(history["cycle_stage"], dtype=float)
    ident = np.asarray(history["identity_state"], dtype=float)

    # Trim plots to finite prefix (prevents long flat tails after NaN/Inf)
    t_plot, (d_vm_p, d_cm_p, d_vc_p, mm_p, z_p, kappa_p, cycle_p, ident_p), _ = _trim_to_finite_prefix(
        t, d_vm, d_cm, d_vc, macro_minus, z, kappa, cycle, ident
    )

    # Main plot: alignment diagnostics + order parameter
    plt.figure()
    plt.plot(t_plot, d_vm_p, label="dot_vec_macro")
    plt.plot(t_plot, d_cm_p, label="dot_chiral_macro")
    plt.plot(t_plot, d_vc_p, label="dot_vec_chiral")
    plt.plot(t_plot, mm_p, label="macro_minus_chiral", linewidth=2)
    plt.ylim(-1.05, 1.05)
    plt.xlabel("t")
    plt.ylabel("dot")
    plt.title(title)
    plt.legend()
    plt.tight_layout()
    plt.savefig(out_png, dpi=160)
    plt.close()

    # Context plot (z, kappa)
    out_png2 = out_png.replace(".png", "_context.png")
    plt.figure()
    plt.plot(t_plot, z_p, label="z")
    plt.plot(t_plot, kappa_p, label="kappa")
    plt.xlabel("t")
    plt.ylabel("value")
    plt.title(title + " (context)")
    plt.legend()
    plt.tight_layout()
    plt.savefig(out_png2, dpi=160)
    plt.close()

    # Discrete states (cycle_stage, identity_state)
    out_png3 = out_png.replace(".png", "_states.png")
    plt.figure()
    plt.step(t_plot, cycle_p, where="post", label="cycle_stage")
    plt.step(t_plot, ident_p, where="post", label="identity_state")
    plt.xlabel("t")
    plt.ylabel("state")
    plt.title(title + " (states)")
    plt.legend()
    plt.tight_layout()
    plt.savefig(out_png3, dpi=160)
    plt.close()


def summarize_run(history: Dict[str, Any]) -> Dict[str, Any]:
    d_vm = np.asarray(history["dot_vec_macro"], dtype=float)
    d_cm = np.asarray(history["dot_chiral_macro"], dtype=float)
    d_vc = np.asarray(history["dot_vec_chiral"], dtype=float)
    z = np.asarray(history["z"], dtype=float)
    kappa = np.asarray(history["kappa"], dtype=float)

    # detect finite prefix (trim to meaningful part)
    t = np.asarray(history["t"], dtype=float)
    _, (d_vm, d_cm, d_vc, z, kappa), finite_last = _trim_to_finite_prefix(t, d_vm, d_cm, d_vc, z, kappa)

    macro_minus_chiral = d_vm - d_vc

    frac_macro_wins = float(np.mean(macro_minus_chiral > 0.0)) if macro_minus_chiral.size else float("nan")
    frac_chiral_wins = float(np.mean(macro_minus_chiral < 0.0)) if macro_minus_chiral.size else float("nan")

    frac_vec_macro_locked = float(np.mean(d_vm >= 0.9)) if d_vm.size else float("nan")
    frac_vec_chiral_locked = float(np.mean(d_vc >= 0.9)) if d_vc.size else float("nan")

    return {
        "n_steps": int(len(history["kappa"])),
        "finite_last_step": finite_last,

        "dot_vec_macro_mean": float(np.nanmean(d_vm)) if d_vm.size else float("nan"),
        "dot_vec_macro_std": float(np.nanstd(d_vm)) if d_vm.size else float("nan"),

        "dot_chiral_macro_mean": float(np.nanmean(d_cm)) if d_cm.size else float("nan"),
        "dot_chiral_macro_std": float(np.nanstd(d_cm)) if d_cm.size else float("nan"),

        "dot_vec_chiral_mean": float(np.nanmean(d_vc)) if d_vc.size else float("nan"),
        "dot_vec_chiral_std": float(np.nanstd(d_vc)) if d_vc.size else float("nan"),

        "macro_minus_chiral_mean": float(np.nanmean(macro_minus_chiral)) if macro_minus_chiral.size else float("nan"),
        "macro_minus_chiral_std": float(np.nanstd(macro_minus_chiral)) if macro_minus_chiral.size else float("nan"),
        "frac_macro_wins": frac_macro_wins,
        "frac_chiral_wins": frac_chiral_wins,
        "frac_vec_macro_locked_ge_0p9": frac_vec_macro_locked,
        "frac_vec_chiral_locked_ge_0p9": frac_vec_chiral_locked,

        "z_mean": float(np.nanmean(z)) if z.size else float("nan"),
        "kappa_mean": float(np.nanmean(kappa)) if kappa.size else float("nan"),
        "kappa_max": float(np.nanmax(kappa)) if kappa.size else float("nan"),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", nargs="+", type=int, required=True)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--dt", type=float, default=0.02)
    ap.add_argument("--out", type=str, default="out_alignment")

    # Core params you commonly scan
    ap.add_argument("--g", type=float, default=0.667)
    ap.add_argument("--eps", type=float, default=0.003)
    ap.add_argument("--k3", type=float, default=1.0)  # kept for CLI compatibility (not used in init)
    ap.add_argument("--lam", type=float, default=0.0)  # lambda_phase
    ap.add_argument("--phi_step", type=int, default=1)

    # Z blend params (optional overrides)
    ap.add_argument("--z_alpha", type=float, default=1.0)
    ap.add_argument("--z_beta", type=float, default=0.5)

    args = ap.parse_args()
    _ensure_dir(args.out)

    summary_path = os.path.join(args.out, "bottomlid_summary.csv")
    summary_rows: List[Dict[str, Any]] = []

    for seed in args.seeds:
        params = ModelParams(
            g=args.g,
            eps=args.eps,
            lambda_phase=args.lam,
            phi_step_per_iter=args.phi_step,
            z_alpha=args.z_alpha,
            z_beta=args.z_beta,
        )

        model = TriOctaPhaseLockModel(params)

        # IC init mirrors your diagnostics.py run_ic_scan convention
        rng = np.random.default_rng(seed)
        Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
        Omega0 /= np.linalg.norm(Omega0)
        state = ModelState(Omega=Omega0.astype(np.complex128))

        hist = model.run(
            state,
            n_steps=args.steps,
            dt=args.dt,
            seed=seed,
            version="3.9.4-alignment-diagnostic",
        )

        base = f"seed{seed}_g{args.g:.6f}_eps{args.eps:.6f}_lam{args.lam:.4f}"
        out_png = os.path.join(args.out, base + "_alignment.png")
        title = f"Alignment diagnostic | seed={seed} g={args.g} eps={args.eps} lam={args.lam}"

        plot_alignment_diagnostics(hist, out_png, title)

        row = {
            "seed": seed,
            "g": args.g,
            "eps": args.eps,
            "k3": args.k3,
            "dt": args.dt,
            "steps": args.steps,
            "lam": args.lam,
            "phi_step": args.phi_step,
            "z_alpha": args.z_alpha,
            "z_beta": args.z_beta,
            **summarize_run(hist),
        }
        summary_rows.append(row)

        # Save key time-series
        t = np.asarray(hist["t"], dtype=float)
        d_vm = np.asarray(hist["dot_vec_macro"], dtype=float)
        d_cm = np.asarray(hist["dot_chiral_macro"], dtype=float)
        d_vc = np.asarray(hist["dot_vec_chiral"], dtype=float)
        macro_minus = d_vm - d_vc

        npz_path = os.path.join(args.out, base + "_alignment_arrays.npz")
        np.savez_compressed(
            npz_path,
            t=t,
            dot_vec_macro=d_vm,
            dot_chiral_macro=d_cm,
            dot_vec_chiral=d_vc,
            macro_minus_chiral=macro_minus,
            z=np.asarray(hist["z"], dtype=float),
            kappa=np.asarray(hist["kappa"], dtype=float),
            cycle_stage=np.asarray(hist["cycle_stage"], dtype=int),
            identity_state=np.asarray(hist["identity_state"], dtype=int),
        )

    if summary_rows:
        fieldnames = list(summary_rows[0].keys())
        with open(summary_path, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fieldnames)
            w.writeheader()
            w.writerows(summary_rows)

    print(f"[ok] wrote: {summary_path}")
    print(f"[ok] plots + npz in: {args.out}")


if __name__ == "__main__":
    main()
