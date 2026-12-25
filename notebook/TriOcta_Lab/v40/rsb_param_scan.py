# rsb_param_scan.py
# ================================================================
# Parameter sweep for the Recursive Spectral Branching (RSB) engine.
# ================================================================

import numpy as np
import matplotlib.pyplot as plt

from rsb_model import RSBParams, RSBModel
from diagnostics import analyze_rsb_history
from collections import defaultdict, Counter

def run_single_rsb(
    n_steps=250,
    seed=0,
    **params_overrides,
):
    """
    Runs a single RSB simulation using RSBParams defaults,
    overridden by params_overrides.

    Example overrides:
        kappa_L=..., mu=..., gamma=..., eta=..., alpha=...

    Returns:
        label (Class I_spec / II_spec / III_spec / Transitional)
        obs_dict (containing d, sigma_spec, h series)
    """
    base = RSBParams()
    for key, val in params_overrides.items():
        setattr(base, key, val)

    model = RSBModel(base)
    psi_hist = model.run(n_steps=n_steps, seed=seed)

    stats = analyze_rsb_history(
        psi_hist,
        verbose=False,
    )

    return stats["label"], stats


def param_sweep(
    kappa_L_list,
    mu_list,
    gamma_list,
    eta_list,
    alpha_list,
    n_steps=250,
    seed=0,
    print_live=True,
):
    results = []
    total = (len(kappa_L_list) * len(mu_list) *
             len(gamma_list) * len(eta_list) * len(alpha_list))
    idx = 0

    for kL in kappa_L_list:
        for mu in mu_list:
            for gamma in gamma_list:
                for eta in eta_list:
                    for alpha in alpha_list:
                        idx += 1

                        if print_live:
                            print(
                                f"[{idx}/{total}] kL={kL:.3f}, mu={mu:.3f}, "
                                f"gamma={gamma:.3f}, eta={eta:.3f}, alpha={alpha:.3f} ...",
                                end=" "
                            )

                        label, stats = run_single_rsb(
                            n_steps=n_steps,
                            seed=seed,
                            kappa_L=kL,
                            mu=mu,
                            gamma=gamma,
                            eta=eta,
                            alpha=alpha,
                        )

                        results.append({
                            "kappa_L": kL,
                            "mu": mu,
                            "gamma": gamma,
                            "eta": eta,
                            "alpha": alpha,
                            "label": label,
                            "mean_d": stats["d_series"][-50:].mean(),
                            "mean_s": stats["sigma_spec_series"][-50:].mean(),
                            "mean_h": stats["h_series"][-50:].mean(),
                        })

                        if print_live:
                            print(label)

    return results

def summarize_by_alpha(results):
    """
    Group classification counts by alpha and print a small table
    for each alpha value.

    Args:
        results: list of dicts produced by param_sweep, each with
                 keys including "alpha" and "label".

    Returns:
        counts_by_alpha: dict[alpha] -> Counter({label: count, ...})
    """
    counts_by_alpha = defaultdict(Counter)

    for r in results:
        alpha = r.get("alpha", 0.0)
        label = r["label"]
        counts_by_alpha[alpha][label] += 1

    print("\n==== Summary by alpha ====")
    for alpha in sorted(counts_by_alpha.keys()):
        c = counts_by_alpha[alpha]
        total = sum(c.values())
        print(f"\nalpha = {alpha:.3f}  (total runs: {total})")
        # Print labels in descending count order
        for label, ct in c.most_common():
            frac = ct / total if total > 0 else 0.0
            print(f"  {label:22s}: {ct:4d}  ({frac:6.1%})")

    return counts_by_alpha

def summarize_results(results):
    """
    Print how many runs fell into each class.
    """
    counts = {}
    for r in results:
        counts[r["label"]] = counts.get(r["label"], 0) + 1

    print("\n==== Summary ====")
    for lbl, ct in counts.items():
        print(f"{lbl:22s}: {ct}")

    return counts

def aggregate_by_alpha(results):
    """
    Aggregate class counts per alpha.

    Returns:
        alpha_counts: dict[alpha] -> dict[label] -> count
    """
    alpha_counts = {}
    for r in results:
        a = r["alpha"]
        lbl = r["label"]
        if a not in alpha_counts:
            alpha_counts[a] = {}
        alpha_counts[a][lbl] = alpha_counts[a].get(lbl, 0) + 1
    return alpha_counts


def plot_phase_diagram_by_alpha(results, class_order=None):
    """
    Build a stacked bar plot of regime fractions vs alpha.

    - x-axis: alpha
    - y-axis: fraction of runs (%)
    - stacked segments: Class I_spec, II_spec, III_spec, Transitional / ambiguous

    Assumes `results` entries contain:
        - "alpha"
        - "label"
    """
    alpha_counts = aggregate_by_alpha(results)

    # Sort alphas for nice x-axis ordering
    alphas = sorted(alpha_counts.keys())

    # Determine which labels exist if class_order not given
    if class_order is None:
        labels_set = set()
        for d in alpha_counts.values():
            labels_set.update(d.keys())
        class_order = sorted(labels_set)

    # Build counts matrix: shape (n_classes, n_alphas)
    counts_matrix = []
    for cls in class_order:
        counts_per_alpha = [alpha_counts[a].get(cls, 0) for a in alphas]
        counts_matrix.append(counts_per_alpha)

    # Convert to percentages per alpha
    totals = [sum(col) for col in zip(*counts_matrix)]
    perc_matrix = []
    for row in counts_matrix:
        perc_row = [
            100.0 * (row[j] / totals[j]) if totals[j] > 0 else 0.0
            for j in range(len(alphas))
        ]
        perc_matrix.append(perc_row)

    # Stacked bar chart
    fig, ax = plt.subplots()

    bottom = [0.0] * len(alphas)
    for i, cls in enumerate(class_order):
        ax.bar(
            range(len(alphas)),
            perc_matrix[i],
            bottom=bottom,
            label=cls,
        )
        # Update stack
        bottom = [bottom[j] + perc_matrix[i][j] for j in range(len(alphas))]

    ax.set_xticks(range(len(alphas)))
    ax.set_xticklabels([f"{a:.3f}" for a in alphas])
    ax.set_xlabel(r"Spectral contraction strength $\alpha$")
    ax.set_ylabel("Fraction of runs (%)")
    ax.set_title("RSB Regime Fractions vs. Contraction α")
    ax.legend()

    fig.tight_layout()
    return fig, ax


if __name__ == "__main__":
    print("Starting EXTENDED RSB parameter sweep...\n")

    # Wide ranges meant to see multiple regimes once thresholds and contraction
    # are tuned correctly.
    kappa_L_list = [0.005, 0.01, 0.02, 0.05, 0.1]
    mu_list      = [0.1, 0.3, 0.6, 1.0, 1.5]
    gamma_list   = [0.05, 0.10, 0.20, 0.30, 0.50]
    eta_list     = [0.001, 0.005, 0.01]

    # Spectral contraction strength.
    alpha_list   = [0.0, 0.3, 0.6, 0.8]   # from “no projector” to “hammer”

    results = param_sweep(
        kappa_L_list=kappa_L_list,
        mu_list=mu_list,
        gamma_list=gamma_list,
        eta_list=eta_list,
        alpha_list=alpha_list,
        n_steps=300,
        seed=0,
        print_live=True,
    )

    summarize_results(results)
    summarize_by_alpha(results)

    fig, ax = plot_phase_diagram_by_alpha(
        results,
        class_order=[
            "Class I_spec",
            "Class II_spec",
            "Class III_spec",
            "Transitional / ambiguous",
        ],
    )
    plt.show()