# rsb_entropy_demo.py
# ============================================================
# Demo: spectral entropy timelines for different contraction α
# ============================================================

import matplotlib.pyplot as plt

from rsb_model import RSBParams, RSBModel
from spectral_viz import (
    compute_spectral_energy_series,
    compute_spectral_entropy_series,
    plot_spectral_entropy_series,
)


def run_entropy_demo():
    # Baseline parameters: same as in spectral band demo
    base = RSBParams(
        kappa_L=0.02,
        mu=0.6,
        gamma=0.2,
        eta=0.005,
        alpha=0.0,   # will be overwritten in the loop
    )

    alpha_list = [0.0, 0.3, 0.6, 0.8]
    n_steps = 300
    seed = 0

    fig, ax = plt.subplots(figsize=(8, 5))

    for alpha in alpha_list:
        # Construct a fresh params object with the same base knobs,
        # but different contraction strength alpha.
        params = RSBParams(
            kappa_L=base.kappa_L,
            mu=base.mu,
            gamma=base.gamma,
            eta=base.eta,
            alpha=alpha,
        )

        model = RSBModel(params)
        psi_hist = model.run(n_steps=n_steps, seed=seed)

        # Spectral energy per band E_m(t)
        E_t_m = compute_spectral_energy_series(psi_hist)

        # Directly plot entropy from E_t_m — the plotting function
        # will compute H(t) internally.
        plot_spectral_entropy_series(
            E_t_m,
            ax=ax,
            log_base=2.0,
            title="Spectral entropy timeline vs contraction α",
            label=f"α={alpha:.1f}",
        )

    ax.legend()
    plt.tight_layout()
    plt.show()


if __name__ == "__main__":
    run_entropy_demo()

