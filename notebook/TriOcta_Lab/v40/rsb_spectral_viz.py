# rsb_spectral_viz.py
# ------------------------------------------------------
# Helpers for visualizing RSB spectral bands and entropy
# ------------------------------------------------------

import numpy as np
import matplotlib.pyplot as plt

from rsb_model import RSBModel, RSBParams

from diagnostics import (
    analyze_rsb_history,
    compute_spectral_energy_series,
    compute_recursive_velocity,
)

from spectral_viz import (
    compute_spectral_entropy_series,
    plot_spectral_waterfall,
    plot_final_spectrum,
    plot_spectral_entropy_series,
)


def plot_spectral_band_evolution(psi_hist, params, log10=True):
    """
    Heatmap: E_m(t) per band, optionally log10-scaled.
    psi_hist: (T, C, M, H)
    params:  the RSBParams used (just for title metadata)

    Returns:
        fig, ax
    """
    E_t_m = compute_spectral_energy_series(psi_hist)  # (T, M)

    if log10:
        E_plot = np.log10(E_t_m + 1e-12)
        cbar_label = r"$\log_{10} E_m(t)$"
    else:
        E_plot = E_t_m
        cbar_label = r"$E_m(t)$"

    fig, ax = plt.subplots(figsize=(10, 4))
    im = ax.imshow(
        E_plot.T,
        origin="lower",
        aspect="auto",
        interpolation="nearest",
    )
    fig.colorbar(im, label=cbar_label, ax=ax)
    ax.set_xlabel("time step")
    ax.set_ylabel("phase index m")
    ax.set_title(
        f"Spectral band evolution (kL={params.kappa_L}, mu={params.mu}, "
        f"gamma={params.gamma}, eta={params.eta}, alpha={params.alpha})"
    )
    fig.tight_layout()
    return fig, ax


def plot_final_spectral_energy(psi_hist, params):
    """
    Bar plot: final-time energy E_m(T_final) per band.

    Returns:
        fig, ax
    """
    E_t_m = compute_spectral_energy_series(psi_hist)
    E_final = E_t_m[-1]
    M = E_final.shape[0]

    E_norm = E_final / (E_final.sum() + 1e-12)

    fig, ax = plt.subplots(figsize=(6, 4))
    ax.bar(np.arange(M), E_norm)
    ax.set_xlabel("phase index m")
    ax.set_ylabel(r"$E_m(T_{\rm final})$ (normalized)")
    ax.set_title("Final-time spectral energy per band")
    fig.tight_layout()
    return fig, ax


def plot_spectral_entropy_and_dom_band(stats):
    """
    Uses stats from analyze_rsb_history to show:
      - spectral entropy vs time
      - dominant band index vs time

    Returns:
        fig, axes  (axes[0] = entropy, axes[1] = dom band)
    """
    H_series = stats["spectral_entropy_series"]
    dom_band = stats["dom_band_series"]
    T = len(H_series)

    fig, axes = plt.subplots(2, 1, figsize=(8, 6), sharex=True)

    # entropy
    axes[0].plot(np.arange(T), H_series)
    axes[0].set_ylabel("spectral entropy H(t)")
    axes[0].set_title("Spectral entropy vs time")

    # dominant band index
    axes[1].plot(np.arange(T), dom_band, drawstyle="steps-mid")
    axes[1].set_ylabel("dominant band m0(t)")
    axes[1].set_xlabel("time step")
    axes[1].set_title("Dominant band index vs time")

    fig.tight_layout()
    return fig, axes


def run_rsb_for_params(params: RSBParams, n_steps=300, seed=0):
    """
    Small helper: build model, run it, and analyze.
    Returns (psi_hist, stats_dict).
    """
    model = RSBModel(params)
    psi_hist = model.run(n_steps=n_steps, seed=seed)

    stats = analyze_rsb_history(
        psi_hist,
        verbose=False,
    )
    return psi_hist, stats


def plot_multi_alpha_spectral_bands(base_params, alpha_list, n_steps=300, seed=0):
    """
    For a fixed (kappa_L, mu, gamma, eta), compare spectral band evolution
    for multiple alpha values in a grid of panels.

    Left col: spectral waterfall with regime overlay.
    Right col: final-time spectrum.
    """
    n_alpha = len(alpha_list)
    fig, axes = plt.subplots(n_alpha, 2, figsize=(11, 3 * n_alpha), sharex=False)

    # Ensure axes is always 2D
    if n_alpha == 1:
        axes = np.array([axes])

    for i, alpha in enumerate(alpha_list):
        # --- clone params and change alpha only ---
        params = RSBParams(**vars(base_params))
        params.alpha = alpha

        psi_hist, stats = run_rsb_for_params(params, n_steps=n_steps, seed=seed)

        # spectral energy per band
        E_t_m = stats.get("E_t_m")
        if E_t_m is None:
            E_t_m = compute_spectral_energy_series(psi_hist)

        regime = stats["label"]

        ax_w = axes[i, 0]
        ax_f = axes[i, 1]

        # Waterfall with regime overlay
        title_w = (
            f"α={alpha:.3f} bands\n"
            f"(regime: {regime})"
        )
        plot_spectral_waterfall(
            E_t_m,
            title=title_w,
            log_scale=True,
            ax=ax_w,
        )

        # Final spectrum
        title_f = f"α={alpha:.3f} final spectrum"
        plot_final_spectrum(
            E_t_m,
            title=title_f,
            ax=ax_f,
        )

    fig.suptitle(
        f"RSB spectral bands vs contraction α\n"
        f"(kL={base_params.kappa_L}, mu={base_params.mu}, "
        f"gamma={base_params.gamma}, eta={base_params.eta})",
        y=0.99,
    )

    return fig, axes


def plot_multi_alpha_timeseries(base_params, alpha_list, n_steps=300, seed=0):
    """
    Overlay d(t), sigma_spec(t), and h(t) for different alpha values.

    Returns:
        fig, (ax_d, ax_s, ax_h)
    """
    colors = plt.rcParams["axes.prop_cycle"].by_key()["color"]

    fig, axes = plt.subplots(3, 1, figsize=(8, 9), sharex=True)
    ax_d, ax_s, ax_h = axes

    for i, alpha in enumerate(alpha_list):
        params = RSBParams(**vars(base_params))
        params.alpha = alpha

        model = RSBModel(params)
        psi_hist = model.run(n_steps=n_steps, seed=seed)
        stats = analyze_rsb_history(psi_hist, verbose=False)

        t = np.arange(len(stats["d_series"]))
        c = colors[i % len(colors)]
        label = f"α={alpha:.3f}"

        ax_d.plot(t, stats["d_series"], label=label, color=c)
        ax_s.plot(t, stats["sigma_spec_series"], label=label, color=c)
        ax_h.plot(t, stats["h_series"], label=label, color=c)

    ax_d.set_ylabel("d(t)")
    ax_s.set_ylabel(r"$\sigma_{\rm spec}(t)$")
    ax_h.set_ylabel("h(t)")
    ax_h.set_xlabel("time step")

    ax_d.set_title("Distance d(t) vs time for multiple α")
    ax_s.set_title("Spectral width σ_spec(t) vs time")
    ax_h.set_title("Helicity h(t) vs time")

    ax_d.legend()
    ax_s.legend()
    ax_h.legend()

    fig.tight_layout()
    return fig, axes


def plot_multi_alpha_dom_band_trajectory(
    base_params: RSBParams,
    alpha_list,
    n_steps: int = 300,
    seed: int = 0,
):
    """Plot dominant spectral band trajectories m*(t) for several α values.

    For each α in ``alpha_list`` we:
      1. Clone ``base_params`` with that α.
      2. Run an RSB simulation for ``n_steps``.
      3. Compute the spectral energy E_t_m and dominant band index m*(t).
      4. Classify the regime via analyze_rsb_history.
      5. Overlay m*(t) as a step plot on a shared axes, labeled with α and regime.

    This shows how quickly different contraction strengths lock into
    a band, or whether they keep hopping between bands, together with
    the Class I/II/III_spec regime for each curve.
    """
    fig, ax = plt.subplots(figsize=(8, 4))

    for alpha in alpha_list:
        # Clone base params and override alpha only
        params_dict = vars(base_params).copy()
        params_dict["alpha"] = alpha
        p = RSBParams(**params_dict)

        model = RSBModel(p)
        psi_hist = model.run(n_steps=n_steps, seed=seed)

        # Spectral energy and dominant band index
        E_t_m = compute_spectral_energy_series(psi_hist)  # (T, M)
        m_star = np.argmax(E_t_m, axis=1)                 # (T,)

        # Regime classification (no extra run, just diagnostics)
        stats = analyze_rsb_history(psi_hist, verbose=False)
        regime = stats["label"]

        t = np.arange(m_star.shape[0])
        ax.step(
            t,
            m_star,
            where="post",
            label=f"α={alpha:.3f} ({regime})",
        )

    ax.set_xlabel("time step")
    ax.set_ylabel("dominant band index $m^*(t)$")
    ax.set_title(
        "Dominant spectral band trajectory vs contraction α\n"
        f"(kL={base_params.kappa_L}, mu={base_params.mu}, "
        f"γ={base_params.gamma}, η={base_params.eta})"
    )
    ax.legend()
    fig.tight_layout()
    return fig, ax

def plot_recursive_velocity(stats, ax=None):
    """
    Plot recursive velocity v_rec(n) = |ΔH(n)| based on spectral entropy.

    stats: dict returned by analyze_rsb_history.
    """
    H_series = stats.get("spectral_entropy_series", None)
    if H_series is None:
        raise ValueError("stats does not contain 'spectral_entropy_series'")

    H = np.asarray(H_series, dtype=float)
    v_rec = compute_recursive_velocity(H)

    if ax is None:
        fig, ax = plt.subplots(figsize=(6, 3))
    else:
        fig = ax.figure

    t = np.arange(len(v_rec), dtype=float)
    ax.plot(t, v_rec, lw=1.5)
    ax.set_xlabel("step n")
    ax.set_ylabel(r"$v_{\mathrm{rec}}(n)$")
    ax.set_title("Recursive velocity from entropy changes")

    fig.tight_layout()
    return fig, ax