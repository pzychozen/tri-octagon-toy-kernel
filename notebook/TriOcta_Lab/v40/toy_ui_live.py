# toy_ui_live.py
# ============================================================
# "Live" playground UI:
#   - TriOcta gets a fresh random seed each time you click Run
#   - RSB reads the current TriOcta state and runs once
#   - Good for exploring ensembles rather than strict reproducibility
# ============================================================

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.widgets import Slider, Button

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from physics_sampler2 import sample_physics_observables

from rsb_model import RSBParams, RSBModel
from definitions import analyze_rsb_history
from rsb_spectral_viz import (
    plot_spectral_band_evolution,
    plot_final_spectral_energy,
    plot_spectral_entropy_and_dom_band,
    plot_recursive_velocity,
)


def run_triocta(eps, g, k3_scale, noise_sigma, n_steps=200, dt=0.05, seed=None):
    rng = np.random.default_rng(seed)
    k_vals = default_k_triplet().copy()
    k_vals[2] *= k3_scale

    params = ModelParams(eps=eps, g=g, k_vals=k_vals)

    Omega0 = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    Omega0 /= np.linalg.norm(Omega0) + 1e-12

    state0 = ModelState(Omega0)
    model = TriOctaPhaseLockModel(params)
    hist = model.run(state0, n_steps=n_steps, dt=dt)
    obs = sample_physics_observables(hist)

    if noise_sigma > 0.0:
        kappa = np.asarray(hist["kappa"])
        z = np.asarray(hist["z"])
        J = np.asarray(obs["J_eff"])

        kappa += noise_sigma * rng.standard_normal(kappa.shape)
        z += noise_sigma * rng.standard_normal(z.shape)
        J += noise_sigma * rng.standard_normal(J.shape)

        hist = dict(hist)
        hist["kappa"] = kappa
        hist["z"] = z
        obs = dict(obs)
        obs["J_eff"] = J

    return hist, obs


def tri_to_rsb_params_live(tri_obs, base_alpha):
    if tri_obs is None or "J_eff" not in tri_obs:
        return base_alpha, 0.6, 0.2

    J = np.asarray(tri_obs["J_eff"])
    if J.size == 0:
        return base_alpha, 0.6, 0.2

    J_abs = np.abs(J)
    J_mean = float(J_abs.mean())
    J_max = float(J_abs.max()) if J_abs.max() > 0 else 1.0

    J_norm = np.clip(J_mean / J_max, 0.0, 1.0)
    J_plateau = float(J[-20:].mean()) if J.size > 20 else float(J.mean())
    J_plateau_sign = float(np.sign(J_plateau)) if J_plateau != 0 else 0.0

    alpha_eff = base_alpha * (0.3 + 0.7 * J_norm)
    mu_eff = 0.6 + 0.2 * J_plateau_sign
    gamma_eff = 0.2 * (0.5 + 0.5 * J_norm)

    return alpha_eff, mu_eff, gamma_eff


def launch_live_ui():
    eps0 = 0.05
    g0 = 0.20
    k3_scale0 = 1.0
    noise0 = 0.0

    alpha0 = 0.6

    # Initial TriOcta run with random seed
    hist, obs = run_triocta(eps0, g0, k3_scale0, noise0, seed=np.random.randint(0, 10**9))
    t = np.asarray(hist["t"])
    kappa = np.asarray(hist["kappa"])
    z = np.asarray(hist["z"])
    J = np.asarray(obs["J_eff"])

    fig, (axJ, axKZ) = plt.subplots(2, 1, figsize=(8, 7))
    plt.subplots_adjust(left=0.12, right=0.97, top=0.93, bottom=0.30, hspace=0.35)

    line_J, = axJ.plot(t, J, lw=1.5)
    axJ.set_xlabel("time")
    axJ.set_ylabel(r"$J_{\mathrm{eff}}$")
    axJ.set_title(r"$J_{\mathrm{eff}}(t)$")

    sc_KZ = axKZ.scatter(kappa, z, s=10)
    axKZ.set_xlabel(r"$\kappa$")
    axKZ.set_ylabel(r"$Z$")
    axKZ.set_title(r"$(\kappa, Z)$ trajectory")

    rsb_text = fig.text(
        0.99, 0.97, "RSB live: (none yet)",
        ha="right",
        va="top",
        fontsize=9,
        color="0.25",
        bbox=dict(boxstyle="round,pad=0.2", facecolor="white", edgecolor="0.8", alpha=0.5),
    )

    ax_eps = plt.axes([0.12, 0.23, 0.55, 0.03])
    ax_g   = plt.axes([0.12, 0.18, 0.55, 0.03])
    ax_k3  = plt.axes([0.12, 0.13, 0.55, 0.03])
    ax_n   = plt.axes([0.12, 0.08, 0.55, 0.03])
    ax_alpha = plt.axes([0.12, 0.03, 0.55, 0.03])

    s_eps = Slider(ax_eps, r"$\varepsilon$", 0.01, 0.10, valinit=eps0, valstep=0.005)
    s_g   = Slider(ax_g,   r"$g$",           0.10, 0.30, valinit=g0,   valstep=0.01)
    s_k3  = Slider(ax_k3,  r"$k_3$ scale",   0.5,  3.0,  valinit=k3_scale0)
    s_n   = Slider(ax_n,   r"noise $\sigma$",0.0,  0.10, valinit=noise0)
    s_alpha = Slider(ax_alpha, r'RSB $\alpha$', 0.0, 0.9, valinit=alpha0)

    ax_run = plt.axes([0.70, 0.20, 0.23, 0.06])
    btn_run = Button(ax_run, "Run (Tri + RSB)", hovercolor="0.9")

    def run_once(event=None):
        eps = s_eps.val
        g = s_g.val
        k3_scale = s_k3.val
        noise_sigma = s_n.val
        alpha_slider = s_alpha.val

        seed_tri = np.random.randint(0, 10**9)
        seed_rsb = np.random.randint(0, 10**9)

        hist_new, obs_new = run_triocta(eps, g, k3_scale, noise_sigma, seed=seed_tri)
        t_new = np.asarray(hist_new["t"])
        kappa_new = np.asarray(hist_new["kappa"])
        z_new = np.asarray(hist_new["z"])
        J_new = np.asarray(obs_new["J_eff"])

        line_J.set_xdata(t_new)
        line_J.set_ydata(J_new)
        axJ.relim()
        axJ.autoscale_view()

        sc_KZ.set_offsets(np.column_stack([kappa_new, z_new]))
        axKZ.relim()
        axKZ.autoscale_view()

        alpha_eff, mu_eff, gamma_eff = tri_to_rsb_params_live(obs_new, alpha_slider)

        rsb_params = RSBParams(
            kappa_L=0.02,
            kappa_S=0.3,
            mu=mu_eff,
            gamma=gamma_eff,
            eta=0.005,
            alpha=alpha_eff,
        )
        rsb_model = RSBModel(rsb_params)
        psi_hist = rsb_model.run(n_steps=300, seed=seed_rsb)
        stats = analyze_rsb_history(psi_hist, verbose=False, seed=seed_rsb)

        label = stats.get("meta_label") or stats.get("label", "?")
        H_series = stats.get("spectral_entropy_series")
        H_T = float(np.asarray(H_series)[-1]) if H_series is not None else float("nan")

        rsb_text.set_text(
            "RSB live\n"
            f"α_slider={alpha_slider:.2f}, α_eff={alpha_eff:.2f}\n"
            f"Tri seed={seed_tri}, RSB seed={seed_rsb}\n"
            f"regime={label}, H(T)≈{H_T:.3f}"
        )
        fig.canvas.draw_idle()

        # RSB plots (optional)
        fig1, _ = plot_spectral_band_evolution(psi_hist, rsb_params)
        fig2, _ = plot_final_spectral_energy(psi_hist, rsb_params)
        fig3, _ = plot_spectral_entropy_and_dom_band(stats)
        fig4, _ = plot_recursive_velocity(stats)

        fig1.show()
        fig2.show()
        fig3.show()
        fig4.show()

        print("\n===== toy_ui_live run =====")
        print(f"Tri seed={seed_tri}, RSB seed={seed_rsb}")
        print(f"eps={eps:.3f}, g={g:.3f}, k3_scale={k3_scale:.3f}, noise_sigma={noise_sigma:.3f}")
        print(f"α_slider={alpha_slider:.3f}, α_eff={alpha_eff:.3f}, mu={mu_eff:.3f}, gamma={gamma_eff:.3f}")
        print(f"regime={label}")

    btn_run.on_clicked(run_once)
    plt.show()


if __name__ == "__main__":
    launch_live_ui()
