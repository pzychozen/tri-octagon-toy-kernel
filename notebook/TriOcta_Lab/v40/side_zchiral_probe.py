import argparse
import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from definitions import compute_jeff_series

EPS = 1e-12

def make_initial_state(seed: int) -> ModelState:
    rng = np.random.default_rng(int(seed))
    phases = rng.uniform(0.0, 2.0 * np.pi, size=3)
    amps = rng.uniform(0.05, 0.15, size=3)
    Omega0 = amps * np.exp(1j * phases)
    return ModelState(
        Omega=Omega0.astype(complex),
        phi_index=0,
        cycle_stage=0,
        identity_state=0,
        z=0.0,
        t=0.0,
        step=0,
    )

def run_once(seed: int, steps: int, eps: float, g: float, k3_scale: float, dt: float):
    k_vals = np.array([1.0, 1.0, float(k3_scale)], dtype=float)
    params = ModelParams(eps=float(eps), g=float(g), k_vals=k_vals)

    model = TriOctaPhaseLockModel(params)
    state = make_initial_state(seed)
    hist = model.run(state, n_steps=int(steps), dt=float(dt))
    return hist

def phase_only_chiral(Omega_hist: np.ndarray) -> np.ndarray:
    """Bounded lens: sin(Δphi_ij) from normalized pairwise products."""
    Om = np.asarray(Omega_hist, dtype=np.complex128)
    O1, O2, O3 = Om[:, 0], Om[:, 1], Om[:, 2]

    def s(a, b):
        num = np.conj(a) * b
        den = (np.abs(a) * np.abs(b) + EPS)
        return np.imag(num / den)

    Zp = np.stack([s(O2, O3), s(O3, O1), s(O1, O2)], axis=1).astype(float)
    return Zp

def curvature_proxy(P: np.ndarray) -> np.ndarray:
    """
    Discrete turning-angle proxy for a 3D polyline:
      angle between successive velocity vectors.
    Returns length T-2.
    """
    V = P[1:] - P[:-1]               # T-1 x 3
    a = V[:-1]
    b = V[1:]
    na = np.linalg.norm(a, axis=1) + EPS
    nb = np.linalg.norm(b, axis=1) + EPS
    dots = np.sum(a * b, axis=1) / (na * nb)
    dots = np.clip(dots, -1.0, 1.0)
    return np.arccos(dots)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=2158500047)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--eps", type=float, default=0.02)
    ap.add_argument("--g", type=float, default=0.15)
    ap.add_argument("--k3_scale", type=float, default=1.0)
    ap.add_argument("--dt", type=float, default=0.01)
    ap.add_argument("--zkey", type=str, default="Z_chiral", choices=["Z_chiral","Z_total","Z_macro"])
    args = ap.parse_args()

    hist = run_once(args.seed, args.steps, args.eps, args.g, args.k3_scale, args.dt)

    if "Omega" not in hist:
        raise SystemExit("history missing 'Omega'")

    Om = np.asarray(hist["Omega"], dtype=np.complex128)
    amp_max = np.max(np.abs(Om), axis=1)                 # max_i |Ω_i|
    amp_l2  = np.linalg.norm(Om, axis=1)                 # ||Ω||

    # Primary Z channel
    if args.zkey not in hist:
        raise SystemExit(f"history missing '{args.zkey}'")
    Z = np.asarray(hist[args.zkey], dtype=float)
    Znorm = np.linalg.norm(Z, axis=1)

    # Phase-only lens (bounded)
    Zp = phase_only_chiral(Om)
    Zp_norm = np.linalg.norm(Zp, axis=1)

    # Jeff
    J = np.asarray(compute_jeff_series(hist), dtype=float)
    Jabs = np.abs(J)

    # Outbound/return segmentation by radial derivative of |Z|
    dZr = np.diff(Znorm)
    out_frac = float(np.mean(dZr > 0)) if len(dZr) else 0.0

    # “Sharpness” proxy: turning angles of the Z polyline
    turn = curvature_proxy(Z)
    turn_p95 = float(np.quantile(turn[np.isfinite(turn)], 0.95)) if np.any(np.isfinite(turn)) else float("nan")

    # Correlations (robust, finite-only)
    def corr(a, b):
        m = np.isfinite(a) & np.isfinite(b)
        if np.sum(m) < 10:
            return float("nan")
        aa = a[m] - np.mean(a[m])
        bb = b[m] - np.mean(b[m])
        return float(np.sum(aa*bb) / (np.sqrt(np.sum(aa*aa))*np.sqrt(np.sum(bb*bb)) + EPS))

    c_Z_amp = corr(np.log10(Znorm + EPS), np.log10(amp_max + EPS))
    c_Zp_amp = corr(Zp_norm, np.log10(amp_max + EPS))
    c_Z_J   = corr(Znorm, Jabs)
    c_amp_J = corr(np.log10(amp_max + EPS), Jabs)

    # “Quasi-loop” score: distance end-to-start relative to path length
    path_len = float(np.sum(np.linalg.norm(Z[1:] - Z[:-1], axis=1))) if len(Z) > 1 else 0.0
    closure  = float(np.linalg.norm(Z[-1] - Z[0])) if len(Z) else float("nan")
    loop_score = float(closure / (path_len + EPS))  # smaller is more loop-like

    print("=== Z/Chirality Probe ===")
    print(f"seed={args.seed} steps={args.steps} zkey={args.zkey}")
    print(f"max||Z||={np.nanmax(Znorm):.6g}  median||Z||={np.nanmedian(Znorm):.6g}")
    print(f"max|Omega|={np.nanmax(amp_max):.6g}  median max|Omega|={np.nanmedian(amp_max):.6g}")
    print(f"corr(log||Z||, log max|Omega|) = {c_Z_amp:.4f}")
    print(f"corr(||Z_phase||, log max|Omega|) = {c_Zp_amp:.4f}  (phase-only lens)")
    print(f"corr(||Z||, |J|) = {c_Z_J:.4f}   corr(log max|Omega|, |J|) = {c_amp_J:.4f}")
    print(f"outbound_step_fraction={out_frac:.3f}  (d||Z||>0)")
    print(f"turning_angle_p95(rad)={turn_p95:.4f}  (sharpness proxy)")
    print(f"loop_score(end-start / path_len)={loop_score:.6f}  (smaller => more loop-like)")
    print(f"median turning_angle(rad)={np.nanmedian(turn):.4f}")

if __name__ == "__main__":
    main()
