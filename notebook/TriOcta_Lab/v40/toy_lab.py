# toy_lab.py
# ============================================================
# Small interactive "toy lab" UI for the phase-locking model.
#
# Sliders:
#   - eps (time step / nonlinearity scale)
#   - g   (coupling strength)
#   - k3_scale (scales the 3rd k-well)
#   - noise_sigma (measurement noise on kappa, Z, J_eff)
#
# Plots:
#   - J_eff(t) vs time
#   - (kappa, Z) trajectory scatter
# ============================================================

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.widgets import Slider, Button

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from physics_sampler import sample_physics_observables
from definitions import compute_jeff_series, chirality_sign



def compute_phi_index(Omega, n_corridors=12):
    """
    Reconstruct the SRG corridor index from the complex Omega state.
    Omega: np.ndarray of 3 complex numbers (3-node system).
    We use node 0 by convention.
    """
    ang = np.angle(np.mean(Omega)) % (2*np.pi)
    corridor_width = 2*np.pi / n_corridors
    return int(ang // corridor_width)

def run_model(eps, g, k3_scale, noise_sigma,
              n_steps: int = 200,
              dt: float = 0.05,
              seed: int = 42):
    """
    Run a single toy-model trajectory with given parameters.

    - eps, g: main dynamical parameters
    - k3_scale: multiplicative scaling of the third k-well
    - noise_sigma: standard deviation of measurement noise
      applied to kappa, Z, and J_eff (does NOT change dynamics)
    """
    rng = np.random.default_rng(seed)

    # --- k-values (geometry wells) ---
    # Use the same selector as the main script, but allow scaling of k_3.
    k_vals = default_k_triplet(mode="theta_soft", alpha=1.0).copy()
    k_vals[2] *= k3_scale

    params = ModelParams(
        eps=eps,
        g=g,
        k_vals=k_vals,
    )

    # --- Initial state Ω0 (normalized complex 3-vector) ---
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
    Omega0 /= np.linalg.norm(Omega0) + 1e-12

    state0 = ModelState(Omega=Omega0)
    model = TriOctaPhaseLockModel(params)
    history = model.run(state0, n_steps=n_steps, dt=dt)

    # Physics-shaped observables
    obs = sample_physics_observables(history)
    # Canonical J_eff (avoid drift between sampler variants)
    obs = dict(obs)
    obs["J_eff"] = compute_jeff_series(history)

    # Optional measurement-level noise
    if noise_sigma > 0.0:
        kappa = np.asarray(history["kappa"])
        z = np.asarray(history["z"])
        J = np.asarray(obs["J_eff"])

        kappa_noisy = kappa + noise_sigma * rng.standard_normal(kappa.shape)
        z_noisy = z + noise_sigma * rng.standard_normal(z.shape)
        J_noisy = J + noise_sigma * rng.standard_normal(J.shape)

        history = dict(history)
        history["kappa"] = kappa_noisy
        history["z"] = z_noisy

        obs = dict(obs)
        obs["J_eff"] = J_noisy

    return history, obs, params


def launch_lab():
    # --------------------------------------------------------
    # Initial slider values
    # --------------------------------------------------------
    eps0 = 0.05
    g0 = 0.20
    k3_scale0 = 1.0
    noise0 = 0.0
    n_steps0 = 200
    dt0 = 0.05

    # Initial model run
    hist, obs, params = run_model(
        eps=eps0,
        g=g0,
        k3_scale=k3_scale0,
        noise_sigma=noise0,
        n_steps=n_steps0,
        dt=dt0,
        seed=42,
    )

    t = np.asarray(hist["t"])
    kappa = np.asarray(hist["kappa"])
    z = np.asarray(hist["z"])
    J = np.asarray(obs["J_eff"])

    # --------------------------------------------------------
    # Figure + subplots
    # --------------------------------------------------------
    fig = plt.figure(figsize=(7, 8))
    gs = fig.add_gridspec(3, 1, height_ratios=[1, 1, 1.2])
    axJ   = fig.add_subplot(gs[0])
    axKZ  = fig.add_subplot(gs[1])
    axPHI = fig.add_subplot(gs[2], projection='polar')
    plt.subplots_adjust(left=0.15, bottom=0.30, hspace=0.35)

    # --- J_eff(t) ---
    line_J, = axJ.plot(t, J, lw=1.5)
    axJ.set_xlabel("time")
    axJ.set_ylabel(r"$J_{\mathrm{eff}}$")
    axJ.set_title(r"$J_{\mathrm{eff}}(t)$")

    # Plateau annotation
    if len(J) > 20:
        J_plateau = J[-20:].mean()
    else:
        J_plateau = J.mean()
    J_sign = chirality_sign(J_plateau)
    plateau_text = axJ.text(
        0.02, 0.95,
        f"plateau ≈ {J_plateau:.3f}, sign = {J_sign:+d}",
        transform=axJ.transAxes,
        va="top",
        ha="left",
        fontsize=9,
        bbox=dict(boxstyle="round", facecolor="white", alpha=0.7),
    )

    # --- (kappa, Z) scatter ---
    sc_KZ = axKZ.scatter(kappa, z, s=10)
    axKZ.set_xlabel(r"$\kappa$")
    axKZ.set_ylabel(r"$Z$")
    axKZ.set_title(r"$(\kappa, Z)$ trajectory")

    # Polar corridor wheel
    N = 12  # 12 SRG corridors
    theta_bins = np.linspace(0, 2 * np.pi, N + 1)
    phi_hist = np.zeros(N, dtype=float)

    # Initial histogram from first run
    phi0 = np.asarray(hist["phi_index"], dtype=int)
    for p in phi0:
        phi_hist[p % N] += 1

    phi_hist_plot = phi_hist / phi_hist.max() if phi_hist.max() > 0 else phi_hist

    bars = axPHI.bar(
        theta_bins[:-1],
        phi_hist_plot,
        width=(2 * np.pi / N),
        bottom=0.0,
        color="lightgray",
        edgecolor="k",
        alpha=0.6,
    )
    axPHI.set_ylim(0, 1.0)  # fixed radial scale so bars fill the circle
    axPHI.set_title("Corridor occupancy / strong-Δ sectors", fontsize=10)

    # --------------------------------------------------------
    # Slider axes
    # --------------------------------------------------------
    ax_eps = plt.axes([0.15, 0.20, 0.65, 0.03])
    ax_g   = plt.axes([0.15, 0.15, 0.65, 0.03])
    ax_k3  = plt.axes([0.15, 0.10, 0.65, 0.03])
    ax_n   = plt.axes([0.15, 0.05, 0.65, 0.03])

    s_eps = Slider(
        ax_eps, r"$\varepsilon$",
        0.01, 0.10,
        valinit=eps0,
        valstep=0.005,
    )
    s_g = Slider(
        ax_g, r"$g$",
        0.10, 0.30,
        valinit=g0,
        valstep=0.01,
    )
    s_k3 = Slider(
        ax_k3, r"$k_3\ \mathrm{scale}$",
        0.5, 3.0,
        valinit=k3_scale0,
    )
    s_n = Slider(
        ax_n, r"\mathrm{noise}\ \sigma",
        0.0, 0.10,
        valinit=noise0,
    )

    # --------------------------------------------------------
    # Run button
    # --------------------------------------------------------
    ax_button = plt.axes([0.83, 0.12, 0.10, 0.05])
    btn_run = Button(ax_button, "Run", hovercolor="0.9")

    def update_plots(event=None):
        """Callback: re-run model with current slider values and update plots."""
        eps = s_eps.val
        g = s_g.val
        k3_scale = s_k3.val
        noise_sigma = s_n.val

        # Re-run model with a fresh seed each time for variety
        seed = np.random.randint(0, 10**9)

        history_new, obs_new, params_new = run_model(
            eps=eps,
            g=g,
            k3_scale=k3_scale,
            noise_sigma=noise_sigma,
            n_steps=n_steps0,
            dt=dt0,
            seed=seed,
        )

        t_new = np.asarray(history_new["t"])
        kappa_new = np.asarray(history_new["kappa"])
        z_new = np.asarray(history_new["z"])
        J_new = np.asarray(obs_new["J_eff"])

        # Update J(t)
        line_J.set_xdata(t_new)
        line_J.set_ydata(J_new)
        axJ.relim()
        axJ.autoscale_view()

        # Update plateau annotation
        if len(J_new) > 20:
            J_plateau_new = J_new[-20:].mean()
        else:
            J_plateau_new = J_new.mean()
        J_sign_new = chirality_sign(J_plateau_new)
        plateau_text.set_text(
            f"plateau ≈ {J_plateau_new:.3f}, sign = {J_sign_new:+d}"
        )

        # Update (kappa, Z) scatter
        sc_KZ.set_offsets(np.column_stack([kappa_new, z_new]))
        axKZ.relim()
        axKZ.autoscale_view()

        # --- Compute φ-index per timestep (corridor assignment) ---
        phi_idx = np.asarray(history_new["phi_index"], dtype=int)

        # Rebuild occupancy histogram for this run
        phi_hist[:] = 0.0
        for p in phi_idx:
            phi_hist[p % N] += 1

        if phi_hist.max() > 0:
            phi_hist_plot = phi_hist / phi_hist.max()
        else:
            phi_hist_plot = phi_hist

        # --- Strong-Δ sectors (geometry bursts in (κ,Z)) ---
        dk = np.diff(kappa_new)
        dz = np.diff(z_new)
        mags = np.sqrt(dk**2 + dz**2)
        if mags.max() > 0:
            thr = 0.5 * mags.max()  # same 50% of max rule as main diagnostics
        else:
            thr = np.inf

        big_mask = mags > thr

        # Count strong-Δ occurrences per corridor
        strong_counts = np.zeros(N, dtype=int)
        # Align big_mask (length N-1) with phi_idx[1:] (post-jump corridor)
        for i, is_big in enumerate(big_mask):
            if is_big:
                sector = phi_idx[i + 1] % N
                strong_counts[sector] += 1

        # Update polar bars: height = occupancy, color = strong-Δ presence
        for i, bar in enumerate(bars):
            bar.set_height(phi_hist_plot[i])
            if strong_counts[i] > 0:
                bar.set_color("red")
                bar.set_alpha(0.8)
            else:
                bar.set_color("lightgray")
                bar.set_alpha(0.6)

        # Remove previous pointer
        if hasattr(axPHI, "_pointer"):
            axPHI._pointer.remove()

        # Plot new pointer
        final_phi = phi_idx[-1]
        pointer_angle = (final_phi + 0.5) * (2*np.pi/N)
        axPHI._pointer = axPHI.plot(
            [pointer_angle, pointer_angle],
            [0, 1.1],
            color="red",
            lw=2.0,
        )[0]

        # Print a small console summary
        print("\n===== toy_lab run =====")
        print(f"eps={eps:.3f}, g={g:.3f}, k3_scale={k3_scale:.3f}, noise_sigma={noise_sigma:.3f}")
        print("k_vals used:", params_new.k_vals)
        print(f"J_eff plateau ≈ {J_plateau_new:.4f}, sign={J_sign_new:+d}")

        fig.canvas.draw_idle()

    # Connect button
    btn_run.on_clicked(update_plots)

    # (We keep sliders passive; they only take effect when Run is clicked.)

    plt.show()


if __name__ == "__main__":
    launch_lab()
