# chirality_param_scan.py
# =======================
# Scan (g, eps, lambda_vp) and see how often the toy model
# ends on + vs - chirality, and whether sign flips occur.

import numpy as np
import csv
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from physics_sampler import sample_physics_observables


def run_single(params: ModelParams, seed: int, n_steps: int = 200, dt: float = 0.05):
    """
    Run a single TriOcta toy simulation and return the J_eff time series.
    """
    rng = np.random.default_rng(seed)
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))

    state = ModelState(Omega=Omega0)
    model = TriOctaPhaseLockModel(params)
    hist = model.run(state, n_steps=n_steps, dt=dt)

    obs = sample_physics_observables(hist)
    J = np.asarray(obs["J_eff"])
    return J


def classify_run(J: np.ndarray, eps_zero: float = 1e-6):
    """
    Classify a run by:
      - final sign of J
      - whether any sign flip occurred (ignoring near-zero noise).
    """
    J = np.asarray(J)
    if len(J) == 0:
        return 0, False

    # Final sign
    J_final = J[-1]
    if J_final > eps_zero:
        final_sign = +1
    elif J_final < -eps_zero:
        final_sign = -1
    else:
        final_sign = 0

    # Sign flip detection over the run
    sign_series = np.sign(J)
    # Treat near-zero as +1 for continuity, but mask tiny values first
    mask_tiny = np.abs(J) < eps_zero
    sign_series[mask_tiny] = 0

    # Reduce sequences of zeros by forward-filling the last non-zero sign
    last = 0
    for i in range(len(sign_series)):
        if sign_series[i] == 0:
            sign_series[i] = last
        else:
            last = sign_series[i]

    # Now detect flips
    flips = 0
    last = sign_series[0]
    for s in sign_series[1:]:
        if s != 0 and last != 0 and s != last:
            flips += 1
        if s != 0:
            last = s

    any_flip = flips > 0
    return final_sign, any_flip


def main():
    # =========================
    # Parameter grids to scan
    # =========================
    g_values       = list(np.linspace(0.10, 0.30, 5))      # 0.10, 0.15, 0.20, 0.25, 0.30
    eps_values     = list(np.linspace(0.02, 0.08, 4))      # 0.02, 0.04, 0.06, 0.08
    lambda_values  = list(np.linspace(0.40, 0.90, 6))      # 0.40 ... 0.90

    n_seeds   = 12000      # runs per parameter triple
    n_steps   = 500
    dt        = 0.05

    print("=== Chirality parameter scan ===")
    print(f"g grid       : {g_values}")
    print(f"eps grid     : {eps_values}")
    print(f"lambda_vp grid: {lambda_values}")
    print(f"seeds / point: {n_seeds}")
    print("")

    results = []

    for g in g_values:
        for eps in eps_values:
            for lam in lambda_values:
                # Construct params for this triple
                k_vals = default_k_triplet(mode="theta_soft", alpha=1.0)
                params = ModelParams(
                    eps=eps,
                    g=g,
                    k_vals=k_vals,
                    lambda_vp=lam,
                )

                count_pos = 0
                count_neg = 0
                count_zero = 0
                count_flips = 0
                mean_absJ_final = []

                for seed in range(n_seeds):
                    J = run_single(params, seed=seed, n_steps=n_steps, dt=dt)
                    final_sign, any_flip = classify_run(J)

                    if final_sign > 0:
                        count_pos += 1
                    elif final_sign < 0:
                        count_neg += 1
                    else:
                        count_zero += 1

                    if any_flip:
                        count_flips += 1

                    mean_absJ_final.append(abs(J[-1]))

                mean_absJ_final = float(np.mean(mean_absJ_final))

                results.append({
                    "g": g,
                    "eps": eps,
                    "lambda_vp": lam,
                    "pos": count_pos,
                    "neg": count_neg,
                    "zero": count_zero,
                    "flips": count_flips,
                    "mean_absJ_final": mean_absJ_final,
                })

                print(
                    f"g={g:.3f}, eps={eps:.3f}, lambda_vp={lam:.3f}  "
                    f"? +:{count_pos:2d}, -:{count_neg:2d}, 0:{count_zero:2d}, "
                    f"flips:{count_flips:2d},  ?|J_final|??{mean_absJ_final:.3e}"
                )

    # Optional: compact summary by sign bias
    print("\n=== Summary by sign bias (over all scanned points) ===")
    total_pos = sum(r["pos"] for r in results)
    total_neg = sum(r["neg"] for r in results)
    total_zero = sum(r["zero"] for r in results)
    total_runs = n_seeds * len(results)

    print(f"Total runs : {total_runs}")
    print(f"Final J>0  : {total_pos}  ({100.0*total_pos/total_runs:.1f}%)")
    print(f"Final J<0  : {total_neg}  ({100.0*total_neg/total_runs:.1f}%)")
    print(f"Final ~0   : {total_zero} ({100.0*total_zero/total_runs:.1f}%)")

        # =========================
    # Write results to CSV
    # =========================
    csv_filename = "chirality_param_scan.csv"
    fieldnames = [
        "g",
        "eps",
        "lambda_vp",
        "n_seeds",
        "pos",
        "neg",
        "zero",
        "flips",
        "mean_absJ_final",
    ]

    with open(csv_filename, mode="w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        for r in results:
            row = {
                "g": r["g"],
                "eps": r["eps"],
                "lambda_vp": r["lambda_vp"],
                "n_seeds": n_seeds,
                "pos": r["pos"],
                "neg": r["neg"],
                "zero": r["zero"],
                "flips": r["flips"],
                "mean_absJ_final": r["mean_absJ_final"],
            }
            writer.writerow(row)

    print(f"\n[chirality_param_scan] Wrote {len(results)} rows to {csv_filename}")


if __name__ == "__main__":
    main()
