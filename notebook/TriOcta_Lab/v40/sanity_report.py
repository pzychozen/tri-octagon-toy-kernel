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
    hist = model.run(make_initial_state(seed), n_steps=int(steps), dt=float(dt))
    return hist

def first_commit_time(J: np.ndarray, t: np.ndarray, thr: float = 1e-6, hold: int = 50):
    """
    First time index where |J|>thr and stays >thr for 'hold' steps.
    Returns (t_commit, sign) or (None, 0) if not found.
    """
    Jabs = np.abs(J)
    n = len(Jabs)
    for i in range(0, max(0, n - hold)):
        if np.all(Jabs[i:i+hold] > thr):
            s = int(np.sign(np.nanmedian(J[i:i+hold])))
            return float(t[i]), s
    return None, 0

def stats_vec(name, X):
    X = np.asarray(X, dtype=float)
    if X.size == 0:
        return f"{name}: empty"
    finite = np.isfinite(X)
    frac_bad = 1.0 - float(np.mean(finite))
    if np.any(finite):
        xf = X[finite]
        return (f"{name}: med={np.median(xf):.4g}  p95={np.percentile(xf,95):.4g}  "
                f"max={np.max(xf):.4g}  bad_frac={frac_bad:.3f}")
    return f"{name}: all non-finite (bad_frac=1.000)"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--eps", type=float, required=True)
    ap.add_argument("--g", type=float, required=True)
    ap.add_argument("--k3_scale", type=float, required=True)
    ap.add_argument("--dt", type=float, required=True)
    ap.add_argument("--n_corridors", type=int, default=12)
    args = ap.parse_args()

    hist = run_once(args.seed, args.steps, args.eps, args.g, args.k3_scale, args.dt)

    t = np.asarray(hist.get("t", []), dtype=float)
    Om = np.asarray(hist.get("Omega", []), dtype=np.complex128)
    phi = np.asarray(hist.get("phi_index", []), dtype=int)
    kappa = np.asarray(hist.get("kappa", []), dtype=float)

    # Omega amplitude diagnostics
    amp_max = np.nanmax(np.abs(Om), axis=1) if Om.size else np.array([])
    amp_l2  = np.linalg.norm(Om, axis=1) if Om.size else np.array([])

    # Jeff / chirality commitment
    J = np.asarray(compute_jeff_series(hist), dtype=float)
    t_commit, s_commit = first_commit_time(J, t, thr=1e-6, hold=50)

    # Z norms if present
    def znorm(key):
        if key not in hist:
            return np.array([])
        Z = np.asarray(hist[key], dtype=float)
        if Z.ndim != 2 or Z.shape[1] != 3:
            return np.array([np.nan])
        return np.linalg.norm(Z, axis=1)

    Zt = znorm("Z_total")
    Zm = znorm("Z_macro")
    Zc = znorm("Z_chiral")

    # Corridor usage histogram
    corr_hist = None
    if phi.size:
        corr_hist = np.bincount(phi % args.n_corridors, minlength=args.n_corridors)

    # Print report
    print("=== Sanity Report ===")
    print(f"seed={args.seed} steps={args.steps}  eps={args.eps} g={args.g} k3={args.k3_scale} dt={args.dt}")
    print(stats_vec("kappa", kappa))
    print(stats_vec("max|Omega_i|", amp_max))
    print(stats_vec("||Omega||", amp_l2))
    print(stats_vec("|J_eff|", np.abs(J)))

    if t_commit is None:
        print("J_commit: not found (|J| did not stay above threshold)")
    else:
        print(f"J_commit: t≈{t_commit:.4g}, sign={s_commit:+d}")

    if Zt.size: print(stats_vec("||Z_total||", Zt))
    if Zm.size: print(stats_vec("||Z_macro||", Zm))
    if Zc.size: print(stats_vec("||Z_chiral||", Zc))

    if corr_hist is not None:
        top = int(np.argmax(corr_hist))
        print(f"corridors: counts={corr_hist.tolist()}  top={top} (n={int(corr_hist[top])})")

    # Non-finite check summary
    def frac_nonfinite(A):
        A = np.asarray(A)
        if A.size == 0: return 0.0
        return float(np.mean(~np.isfinite(A)))

    print(f"nonfinite: Omega={frac_nonfinite(Om):.4f}, kappa={frac_nonfinite(kappa):.4f}, J={frac_nonfinite(J):.4f}")

if __name__ == "__main__":
    main()
