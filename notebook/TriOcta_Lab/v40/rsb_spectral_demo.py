# rsb_spectral_demo.py
# ================================================================
# Demo script for RSB spectral-band visualizations.
#  1) Multi-α comparison of spectral band evolution
#  2) Single-run waterfall + final spectrum for a chosen α
# ================================================================

import matplotlib.pyplot as plt

from rsb_model import RSBParams, RSBModel
from diagnostics import (
    compute_spectral_energy_series,
    analyze_rsb_history,
)
from spectral_viz import (
    plot_spectral_waterfall,
    plot_final_spectrum,
)
from rsb_spectral_viz import plot_multi_alpha_spectral_bands


def run_single_spectral_demo(params: RSBParams, n_steps: int = 300, seed: int = 0):
    """
    Run one RSB simulation with given params and plot:
      - spectral waterfall E_m(t)
      - final-time spectrum E_m(T_final)

    Also computes RSB observables and prints the regime
    classification (Class I/II/III_spec).
    """
    # 1) Run the RSB model
    model = RSBModel(params)
    psi_hist = model.run(n_steps=n_steps, seed=seed)

    # 2) Spectral energy E_t_m has shape (T, M)
    E_t_m = compute_spectral_energy_series(psi_hist)

    # 3) RSB regime diagnostics (printed to console)
    stats = analyze_rsb_history(
        psi_hist,
        verbose=True,  # prints a one-line summary with <d>, <sigma_spec^2>, <h>
    )
    label = stats["label"]

    title_prefix = (
        f"kL={params.kappa_L}, mu={params.mu}, "
        f"gamma={params.gamma}, eta={params.eta}, alpha={params.alpha}"
    )

    # 4) Time evolution of spectral bands
    plot_spectral_waterfall(
        E_t_m,
        title=f"Spectral band evolution ({title_prefix})\nregime={label}",
        log_scale=True,
    )

    # 5) Final-time spectrum
    plot_final_spectrum(
        E_t_m,
        title=f"Final-time spectral energy per band\nregime={label}",
    )


if __name__ == "__main__":
    # Baseline parameter set; alpha will be overridden inside the multi-α plot.
    base = RSBParams(
        kappa_L=0.02,
        mu=0.6,
        gamma=0.2,
        eta=0.005,
        alpha=0.0,
    )

    # 1) Multi-alpha spectral band comparison
    alpha_list = [0.0, 0.3, 0.6, 0.8]
    plot_multi_alpha_spectral_bands(
        base_params=base,
        alpha_list=alpha_list,
        n_steps=300,
        seed=0,
    )

    # 2) Single-run waterfall + final spectrum at a representative alpha
    single_params = RSBParams(
        kappa_L=base.kappa_L,
        mu=base.mu,
        gamma=base.gamma,
        eta=base.eta,
        alpha=0.6,  # pick one α to inspect in detail
    )
    run_single_spectral_demo(single_params, n_steps=300, seed=0)

    plt.show()
