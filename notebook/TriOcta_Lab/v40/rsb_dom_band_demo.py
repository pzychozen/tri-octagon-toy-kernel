# rsb_dom_band_demo.py
# ================================================================
# Demo: dominant-band trajectories for multiple alpha values.
# Shows how the dominant spectral band m0(t) shifts (or collapses)
# as α changes, and prints the RSB regime for each run.
# ================================================================

import matplotlib.pyplot as plt

from rsb_model import RSBParams, RSBModel
from diagnostics import (
    compute_spectral_energy_series,
    analyze_rsb_history,
)
from rsb_spectral_viz import plot_multi_alpha_dom_band_trajectory


def run_and_classify(params: RSBParams, n_steps: int, seed: int):
    """Run RSB simulation and return (psi_hist, regime_label)."""
    model = RSBModel(params)
    psi_hist = model.run(n_steps=n_steps, seed=seed)

    stats = analyze_rsb_history(psi_hist, verbose=False)
    label = stats["label"]
    print(
        f"[α={params.alpha:.3f}] regime={label} "
        f"(kL={params.kappa_L}, mu={params.mu}, γ={params.gamma}, η={params.eta})"
    )
    return psi_hist, label


if __name__ == "__main__":
    # Base parameter set
    base = RSBParams(
        kappa_L=0.02,
        mu=0.6,
        gamma=0.2,
        eta=0.005,
        alpha=0.0,  # overridden per run
    )

    alpha_list = [0.0, 0.3, 0.6, 0.8]

    # Print regime info for each α before plotting
    for a in alpha_list:
        p = RSBParams(
            kappa_L=base.kappa_L,
            mu=base.mu,
            gamma=base.gamma,
            eta=base.eta,
            alpha=a,
        )
        run_and_classify(p, n_steps=300, seed=0)

    # Actual plot (visual comparison across alpha)
    plot_multi_alpha_dom_band_trajectory(
        base_params=base,
        alpha_list=alpha_list,
        n_steps=300,
        seed=0,
    )

    plt.show()
