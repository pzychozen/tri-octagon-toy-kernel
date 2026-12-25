# rsb_phase_scan.py
# ============================================================
# Simple phase diagram scanner:
#   - sweeps over alpha values and seeds
#   - records meta_label (Class I/II/III_fast/III_slow/...)
#   - prints a small table summary
# ============================================================

import numpy as np

from rsb_model import RSBParams, RSBModel
from diagnostics import analyze_rsb_history


def scan_phase_diagram(
    alpha_list,
    seed_list,
    n_steps=300,
):
    results = []

    for alpha in alpha_list:
        for seed in seed_list:
            params = RSBParams(
                kappa_L=0.02,
                kappa_S=0.3,
                mu=0.6,
                gamma=0.2,
                eta=0.005,
                alpha=alpha,
            )
            model = RSBModel(params)
            psi_hist = model.run(n_steps=n_steps, seed=seed)
            stats = analyze_rsb_history(psi_hist, verbose=False, seed=seed)

            meta_label = stats.get("meta_label") or stats.get("label", "?")
            results.append((alpha, seed, meta_label))

            print(f"alpha={alpha:.3f}, seed={seed:4d} → {meta_label}")

    return results


def main():
    alpha_list = np.linspace(0.0, 0.9, 10)   # coarse alpha scan
    seed_list = list(range(10))              # seeds 0..9

    results = scan_phase_diagram(alpha_list, seed_list)

    # Compact summary: count of each class
    from collections import Counter
    counts = Counter(label for _, _, label in results)

    print("\n=== Phase diagram class counts ===")
    for label, c in counts.items():
        print(f"{label:16s}: {c}")


if __name__ == "__main__":
    main()
