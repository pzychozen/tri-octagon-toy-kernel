# toy_ui.py
# ============================================================
# Interactive UI for:
#   (A) TriOcta phase-lock model (kappa–Z & J_eff)
#   (B) RSB spectral demos (bands, entropy, α scans)
# ============================================================

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.widgets import Slider, Button, RadioButtons, CheckButtons

from mpl_toolkits.mplot3d import Axes3D  # noqa: F401

from provenance import make_run_meta, stamp_run_meta

VERSION = "3.7"

# --- TriOcta core imports ---
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from physics_sampler2 import sample_physics_observables

# --- RSB core imports ---
from rsb_model import RSBParams, RSBModel
from definitions import (
analyze_rsb_history,
    summarize_rsb_seed,
    format_rsb_seed_summary,
    compute_recursive_velocity_geom,
    compute_jeff_series,
    count_sign_flips,
    estimate_chirality_commit_time,
    chirality_sign,)

from rsb_spectral_viz import (
    plot_spectral_band_evolution,
    plot_final_spectral_energy,
    plot_spectral_entropy_and_dom_band,
    plot_multi_alpha_timeseries,
    plot_recursive_velocity,
)

from geometry_3d import history_Zvec_to_xyz


# NEW: helper to run a single RSB simulation
def run_rsb_once(rsb_params, n_steps=300, seed=0):
    """
    Convenience wrapper for the UI:
    - builds RSBModel
    - runs it
    - computes diagnostics
    """
    # Provenance (stable hash of parameters)
    if hasattr(rsb_params, "__dict__"):
        params_dict = dict(rsb_params.__dict__)
    else:
        try:
            from dataclasses import asdict
            params_dict = asdict(rsb_params)
        except Exception:
            params_dict = {"rsb_params": str(rsb_params)}
    meta = make_run_meta(VERSION, int(seed), params_dict)

    rsb_model = RSBModel(rsb_params)
    psi_hist = rsb_model.run(n_steps=n_steps, seed=seed)

    rsb_stats = analyze_rsb_history(
        psi_hist,
        chan_axis=1,      # psi_hist[n, c, m, h]  (adapt if your layout differs)
        phase_axis=2,
        hel_axis=3,
        dark_channels=(1, 2),
        verbose=False,
        seed=seed,
    )
    # Attach provenance
    rsb_stats = dict(rsb_stats)
    rsb_stats["_meta"] = {
        "run_id": meta.run_id,
        "seed": meta.seed,
        "version": meta.version,
        "timestamp_utc": meta.timestamp_utc,
    }
    return psi_hist, rsb_stats


# NEW: mapping from class code/label → human text
_REGIME_VERDICT = {
    "I": "oscillatory / reversible",
    "II": "structured attractor",
    "III": "spectral collapse",
    "T": "transitional / boundary",
}


def format_regime_summary(rsb_stats):
    """
    Format a clean 3-line regime summary using the actual keys:
      - label
      - spectral_entropy_series (H(t))
      - dom_band_series (m0(t))
    """
    import numpy as np

    # 1) Regime label (prefer meta_label if available)
    label = rsb_stats.get("meta_label") or rsb_stats.get("label", "?")

    # 2) Entropy H(T)
    H_series = rsb_stats.get("spectral_entropy_series", None)
    if H_series is not None and len(H_series) > 0:
        H_final = float(np.asarray(H_series)[-1])
        H_str = f"{H_final:.3f}"
    else:
        H_str = "N/A"

    # 3) Dominant band m₀(T)
    m_series = rsb_stats.get("dom_band_series", None)
    if m_series is not None and len(m_series) > 0:
        m_final = int(np.asarray(m_series)[-1])
        m_str = str(m_final)
    else:
        m_str = "N/A"

    # 4) Human verdict (optional)
    # Extract class code like I, II, III from label
    code = str(label).replace("Class", "").strip()
    code = code.split("_")[0]  # e.g. I_spec → I
    verdict = _REGIME_VERDICT.get(code, "")

    # 5) Assemble text
    lines = [
        f"Regime: {label}" + (f" ({verdict})" if verdict else ""),
        f"H(T) ≈ {H_str}",
        f"m₀(T) = {m_str}",
    ]
    return "\n".join(lines)

# ============================================================
# TriOcta model runner
# ============================================================
def run_model(eps, g, k3_scale, noise_sigma, n_steps=200, dt=0.05, seed=42):
    """
    Run one TriOctaPhaseLockModel simulation and return (hist, obs).

    hist: dict with keys including "t", "kappa", "z"
    obs:  dict with keys including "J_eff"
    """
    rng = np.random.default_rng(seed)

    # Parameters
    k_vals = default_k_triplet().copy()
    k_vals[2] *= k3_scale  # see effect on the third well

    params = ModelParams(
        eps=eps,
        g=g,
        k_vals=k_vals,
    )

    params_dict = {
        "eps": float(eps),
        "g": float(g),
        "k3_scale": float(k3_scale),
        "noise_sigma": float(noise_sigma),
        "n_steps": int(n_steps),
        "dt": float(dt),
        "k_vals": [float(x) for x in np.asarray(k_vals).ravel().tolist()],
    }
    meta = make_run_meta(VERSION, int(seed), params_dict)

    # Initial state in channel space
    Omega0 = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    Omega0 /= np.linalg.norm(Omega0) + 1e-12

    state0 = ModelState(Omega0)
    model = TriOctaPhaseLockModel(params)
    hist = model.run(state0, n_steps=n_steps, dt=dt)
    obs = sample_physics_observables(hist)
    # Canonical J_eff derived from Ω (prevents sampler drift)
    obs = dict(obs)
    obs["J_eff"] = compute_jeff_series(hist)

    # Optional measurement noise
    if noise_sigma > 0.0:
        kappa = np.asarray(hist["kappa"])
        z = np.asarray(hist["z"])
        J = np.asarray(obs["J_eff"])

        kappa_noisy = kappa + noise_sigma * rng.standard_normal(kappa.shape)
        z_noisy = z + noise_sigma * rng.standard_normal(z.shape)
        J_noisy = J + noise_sigma * rng.standard_normal(J.shape)

        hist = dict(hist)
        hist["kappa"] = kappa_noisy
        hist["z"] = z_noisy

        obs = dict(obs)
        obs["J_eff"] = J_noisy

    hist = dict(hist)
    hist["_meta"] = {
        "run_id": meta.run_id,
        "seed": meta.seed,
        "version": meta.version,
        "timestamp_utc": meta.timestamp_utc,
    }
    return hist, obs


# ============================================================
# UI launcher
# ============================================================

def launch_ui():
    # -----------------------------
    # Initial slider values (TriOcta)
    # -----------------------------
    eps0 = 0.05
    g0 = 0.20
    k3_scale0 = 1.0
    noise0 = 0.0

    # -----------------------------
    # Initial TriOcta run
    # -----------------------------
    hist, obs = run_model(eps0, g0, k3_scale0, noise0)
    tri_hist = hist
    tri_obs = obs


    t = np.asarray(hist["t"])
    kappa = np.asarray(hist["kappa"])
    z = np.asarray(hist["z"])
    J = np.asarray(obs["J_eff"])

    # --- Figure layout ---
    # Left column: J_eff(t), (kappa, z)
    # Right column: 3D Z-trajectory with toggle (Z_total / Z_macro / Z_chiral)
    fig = plt.figure(figsize=(12.5, 7))
    gs = fig.add_gridspec(
        3, 3,
        width_ratios=[1.0, 1.0, 0.40],   # <- 3rd column is controls
        height_ratios=[1.0, 1.0, 0.8]
    )

    axJ  = fig.add_subplot(gs[0, 0])
    axKZ = fig.add_subplot(gs[1, 0])
    axV  = fig.add_subplot(gs[2, 0])

    axZ3 = fig.add_subplot(gs[:, 1], projection="3d")   # middle column = 3D

    # right column = control panel slots (2D axes)
    ax_ctrl_z  = fig.add_subplot(gs[0, 2])
    ax_ctrl_v  = fig.add_subplot(gs[1, 2])
    ax_ctrl_k  = fig.add_subplot(gs[2, 2])

    # Leave room at bottom for sliders + buttons
    plt.subplots_adjust(left=0.06, right=0.98, top=0.93, bottom=0.30, wspace=0.30, hspace=0.35)

    # J_eff vs time
    line_J, = axJ.plot(t, J, lw=1.5)
    axJ.set_xlabel("time")
    axJ.set_ylabel(r"$J_{\mathrm{eff}}$")
    axJ.set_title(r"$J_{\mathrm{eff}}(t)$")

    # kappa–Z scatter
    sc_KZ = axKZ.scatter(kappa, z, s=10)
    axKZ.set_xlabel(r"$\kappa$")
    axKZ.set_ylabel(r"$Z$")
    axKZ.set_title(r"$(\kappa, Z)$ trajectory")

    # v_rec (geometry-aware) using selected Z component
    try:
        v_geom = compute_recursive_velocity_geom(tri_hist, z_key="Z_total")
    except Exception:
        v_geom = np.zeros(max(0, len(t)-1), dtype=float)
    t_v = t[1:] if len(t) >= 2 else np.asarray([])
    # Primary combined v_rec line (default)
    line_V, = axV.plot(t_v, v_geom, lw=1.5, label="v_rec_geom")
    # Component lines (hidden by default; shown in "components" mode)
    line_dZ, = axV.plot(t_v, np.zeros_like(v_geom), lw=1.2, label="dZ")
    line_dphi, = axV.plot(t_v, np.zeros_like(v_geom), lw=1.2, label="dphi")
    line_dcorr, = axV.plot(t_v, np.zeros_like(v_geom), lw=1.2, label="dcorr")
    line_dkappa, = axV.plot(t_v, np.zeros_like(v_geom), lw=1.2, label="dkappa")
    line_dZ.set_visible(False)
    line_dphi.set_visible(False)
    line_dcorr.set_visible(False)
    line_dkappa.set_visible(False)

    axV.set_xlabel("time")
    axV.set_ylabel("v_rec")
    axV.set_title("v_rec (geom) using Z_total")

    # v_rec display mode: "combined" or "components"
    current_V_mode = "combined"

    include_dkappa = False  # show/weight dkappa in v_rec components

    def _update_vrec_plot(t_series):
        """Update v_rec plot according to current Z key and v-mode."""
        nonlocal current_V_mode
        if t_series is None:
            return
        try:
            if current_V_mode == "components":
                v_geom2, comps = compute_recursive_velocity_geom(tri_hist, z_key=current_Z_key, return_components=True)
                dZ = np.asarray(comps.get("dZ", []), dtype=float)
                dphi = np.asarray(comps.get("dphi", []), dtype=float)
                dcorr = np.asarray(comps.get("dcorr", []), dtype=float)
                dkappa = np.asarray(comps.get("dkappa", []), dtype=float)
                t_v2 = t_series[1:] if len(t_series) >= 2 else np.asarray([])
                line_V.set_visible(False)
                line_dZ.set_visible(True); line_dphi.set_visible(True); line_dcorr.set_visible(True)
                line_dkappa.set_visible(include_dkappa)
                line_dZ.set_xdata(t_v2); line_dZ.set_ydata(dZ)
                line_dphi.set_xdata(t_v2); line_dphi.set_ydata(dphi)
                line_dcorr.set_xdata(t_v2); line_dcorr.set_ydata(dcorr)
                if include_dkappa:
                    line_dkappa.set_xdata(t_v2); line_dkappa.set_ydata(dkappa)
                else:
                    line_dkappa.set_xdata([]); line_dkappa.set_ydata([])
                axV.set_ylabel("components")
                axV.set_title(f"v_rec components using {current_Z_key}")
                axV.legend(loc="upper right", fontsize=8, framealpha=0.5)
            else:
                v_geom2 = compute_recursive_velocity_geom(tri_hist, z_key=current_Z_key, w_kappa=(1.0 if include_dkappa else 0.0))
                t_v2 = t_series[1:] if len(t_series) >= 2 else np.asarray([])
                line_V.set_visible(True)
                line_dZ.set_visible(False); line_dphi.set_visible(False); line_dcorr.set_visible(False); line_dkappa.set_visible(False)
                line_V.set_xdata(t_v2); line_V.set_ydata(v_geom2)
                axV.set_ylabel("v_rec")
                axV.set_title(f"v_rec (geom) using {current_Z_key}")
                # Hide legend in combined mode (cleaner)
                leg = axV.get_legend()
                if leg is not None:
                    leg.remove()
        except Exception:
            # Fallback: clear
            line_V.set_xdata([]); line_V.set_ydata([])
            line_dZ.set_xdata([]); line_dZ.set_ydata([])
            line_dphi.set_xdata([]); line_dphi.set_ydata([])
            line_dcorr.set_xdata([]); line_dcorr.set_ydata([])
            line_dkappa.set_xdata([]); line_dkappa.set_ydata([])
        axV.relim()
        axV.autoscale_view()

    # -----------------------------
    # Z-component 3D trajectory (toggle)
    # -----------------------------
    current_Z_key = "Z_total"

    def _safe_xyz(history, key):
        try:
            return history_Zvec_to_xyz(history, key=key)
        except Exception:
            # If missing, fall back to legacy key
            return history_Zvec_to_xyz(history, key="Z_vec")

    xz, yz, zz = _safe_xyz(tri_hist, current_Z_key)
    line_Z3, = axZ3.plot(xz, yz, zz, lw=1.5)
    axZ3.set_xlabel("Z₁")
    axZ3.set_ylabel("Z₂")
    axZ3.set_zlabel("Z₃")
    axZ3.set_title("Z trajectory: Z_total")

    # ----------------------------
    # Controls (no 3D overlap)
    # Prefer dedicated panel axes if you created them (ax_ctrl_z, ax_ctrl_v, ax_ctrl_k).
    # Otherwise fall back to the old fig.add_axes layout.
    # ----------------------------
    def _prep_ctrl_ax(ax, title: str, fontsize: int = 9):
        ax.set_xticks([]); ax.set_yticks([])
        for spine in ax.spines.values():
            spine.set_visible(False)
        ax.set_title(title, fontsize=fontsize)

    try:
        ax_z_toggle = ax_ctrl_z
        ax_v_toggle = ax_ctrl_v
        ax_kappa_cb = ax_ctrl_k
    except NameError:
        # fallback (old absolute layout)
        ax_z_toggle = fig.add_axes([0.78, 0.70, 0.18, 0.18])
        ax_v_toggle = fig.add_axes([0.78, 0.62, 0.18, 0.08])
        ax_kappa_cb = fig.add_axes([0.78, 0.56, 0.18, 0.05])

    _prep_ctrl_ax(ax_z_toggle, "Z display", fontsize=9)
    z_radio = RadioButtons(ax_z_toggle, ("Z_total", "Z_macro", "Z_chiral"), active=0)

    _prep_ctrl_ax(ax_v_toggle, "v_rec view", fontsize=9)
    v_radio = RadioButtons(ax_v_toggle, ("v_rec", "components"), active=0)

    _prep_ctrl_ax(ax_kappa_cb, "include", fontsize=9)
    kappa_cb = CheckButtons(ax_kappa_cb, ["dkappa"], [False])

    def on_kappa_cb(_label):
        nonlocal include_dkappa
        include_dkappa = not include_dkappa
        _update_vrec_plot(np.asarray(tri_hist["t"]))
        fig.canvas.draw_idle()

    kappa_cb.on_clicked(on_kappa_cb)


    def on_v_toggle(label):
        nonlocal current_V_mode
        current_V_mode = "components" if str(label) == "components" else "combined"
        _update_vrec_plot(np.asarray(tri_hist["t"]))
        fig.canvas.draw_idle()

    v_radio.on_clicked(on_v_toggle)

    def on_z_toggle(label):
        nonlocal current_Z_key
        current_Z_key = str(label)
        x, y, z3 = _safe_xyz(tri_hist, current_Z_key)
        line_Z3.set_data(x, y)
        line_Z3.set_3d_properties(z3)
        axZ3.set_title(f"Z trajectory: {current_Z_key}")
        axZ3.relim()
        axZ3.autoscale_view()
        # keep v_rec plot synced to chosen Z component
        _update_vrec_plot(np.asarray(tri_hist["t"]))
        fig.canvas.draw_idle()

    z_radio.on_clicked(on_z_toggle)

    # RSB state trackers
    last_rsb_stats = None
    last_rsb_seed = None

    # --- RSB regime overlay in figure margin (not over data) ---
    rsb_text = fig.text(
        0.99, 0.97, "RSB: (none yet)",
        ha="right",
        va="top",
        fontsize=9,
        color="0.25",
        bbox=dict(
            boxstyle="round,pad=0.2",
            facecolor="white",
            edgecolor="0.8",
            alpha=0.5,
        ),
    )

    # --- TriOcta provenance (lower-left) ---
    tri_text = fig.text(
        0.01, 0.01,
        f"TriOcta: {tri_hist.get('_meta', {}).get('run_id', 'no-run-id')}",
        ha="left",
        va="bottom",
        fontsize=8,
        color="0.25",
    )

    # -----------------------------
    # Slider axes (TriOcta parameters)
    # -----------------------------
    # x, y, w, h in figure coordinates
    ax_eps = plt.axes([0.12, 0.23, 0.55, 0.03])
    ax_g   = plt.axes([0.12, 0.18, 0.55, 0.03])
    ax_k3  = plt.axes([0.12, 0.13, 0.55, 0.03])
    ax_n   = plt.axes([0.12, 0.08, 0.55, 0.03])
    ax_seed = plt.axes([0.12, 0.28, 0.55, 0.03])

    s_eps = Slider(ax_eps, r"$\varepsilon$", 0.01, 0.10, valinit=eps0, valstep=0.005)
    s_g   = Slider(ax_g,   r"$g$",           0.10, 0.30, valinit=g0,   valstep=0.01)
    s_k3  = Slider(ax_k3,  r"$k_3$ scale",   0.5,  3.0,  valinit=k3_scale0)
    s_n   = Slider(ax_n,   r"noise $\sigma$",0.0,  0.10, valinit=noise0)
    # RSB seed slider
    ax_seed = plt.axes([0.12, 0.28, 0.55, 0.03])
    s_seed = Slider(
        ax_seed,
        "RSB seed",
        0,
        999,
        valinit=0,
        valstep=1,
    )

    # -----------------------------
    # Buttons in their own row
    # -----------------------------
    ax_btn_run   = plt.axes([0.70, 0.23, 0.23, 0.05])
    ax_btn_rsb1  = plt.axes([0.70, 0.16, 0.23, 0.05])
    ax_btn_rsb2  = plt.axes([0.70, 0.09, 0.23, 0.05])
    ax_btn_seed  = plt.axes([0.70, 0.02, 0.23, 0.05])

    btn_run        = Button(ax_btn_run,  "Run TriOcta",      hovercolor="0.9")
    btn_rsb_single = Button(ax_btn_rsb1, "RSB: single run", hovercolor="0.9")
    btn_rsb_multi  = Button(ax_btn_rsb2, "RSB: α sweep",    hovercolor="0.9")
    btn_seed       = Button(ax_btn_seed, "RSB: seed info", hovercolor="0.9")

    # -----------------------------
    # RSB alpha slider (narrow, under buttons)
    # -----------------------------
    ax_alpha = plt.axes([0.12, 0.03, 0.55, 0.03])
    s_alpha = Slider(
        ax_alpha,
        r'RSB $\alpha$',
        0.0,
        0.9,
        valinit=0.6,
    )

    # -----------------------------
    # TriOcta update callback
    # -----------------------------
    def update_plots(event=None):
        nonlocal tri_hist, tri_obs

        eps = s_eps.val
        g = s_g.val
        k3_scale = s_k3.val
        noise_sigma = s_n.val

        hist_new, obs_new = run_model(eps, g, k3_scale, noise_sigma)
        tri_hist, tri_obs = hist_new, obs_new
        t_new = np.asarray(hist_new["t"])
        kappa_new = np.asarray(hist_new["kappa"])
        z_new = np.asarray(hist_new["z"])
        J_new = np.asarray(obs_new["J_eff"])

        # Update J(t)
        line_J.set_xdata(t_new)
        line_J.set_ydata(J_new)
        axJ.relim()
        axJ.autoscale_view()

        # Update (kappa, Z) scatter
        sc_KZ.set_offsets(np.column_stack([kappa_new, z_new]))
        axKZ.relim()
        axKZ.autoscale_view()

        # Update Z 3D trajectory according to the current toggle
        x, y, z3 = _safe_xyz(tri_hist, current_Z_key)
        line_Z3.set_data(x, y)
        line_Z3.set_3d_properties(z3)
        axZ3.set_title(f"Z trajectory: {current_Z_key}")
        # Update v_rec plot (combined or components) synced to current Z key
        _update_vrec_plot(t_new)


        # Update provenance stamp
        tri_text.set_text(f"TriOcta: {tri_hist.get('_meta', {}).get('run_id', 'no-run-id')}")

        fig.canvas.draw_idle()

    btn_run.on_clicked(update_plots)

    # Sliders only change values; Run triggers computation
    s_eps.on_changed(lambda val: None)
    s_g.on_changed(lambda val: None)
    s_k3.on_changed(lambda val: None)
    s_n.on_changed(lambda val: None)

    def tri_to_rsb_params(tri_obs, base_alpha):
        """
        Map the current TriOcta state into small adjustments
        to RSB parameters.

        - base_alpha: value from the RSB alpha slider
        - tri_obs: latest TriOcta observables dict (or None)

        Returns:
            alpha_eff, mu_eff, gamma_eff
        """
        # Defaults if we have no TriOcta data yet
        if tri_obs is None or "J_eff" not in tri_obs:
            return base_alpha, 0.6, 0.2

        J = np.asarray(tri_obs["J_eff"])
        if J.size == 0:
            return base_alpha, 0.6, 0.2

        # Coherence and chirality
        J_abs = np.abs(J)
        J_mean = float(J_abs.mean())
        J_max = float(J_abs.max()) if J_abs.max() > 0 else 1.0

        J_norm = np.clip(J_mean / J_max, 0.0, 1.0)  # [0,1]
        J_sign = float(np.sign(J[-1])) if J[-1] != 0 else 0.0

        # Optional: use plateau sign as chirality selector
        if J.size > 20:
            J_plateau = float(J[-20:].mean())
        else:
            J_plateau = float(J.mean())
        J_plateau_sign = float(np.sign(J_plateau)) if J_plateau != 0 else 0.0

        # Alpha stronger when TriOcta is more phase-locked
        alpha_eff = base_alpha * (0.3 + 0.7 * J_norm)

        # Slightly tilt mu by chirality
        mu_eff = 0.6 + 0.2 * J_plateau_sign

        # Damping scales with coherence
        gamma_eff = 0.2 * (0.5 + 0.5 * J_norm)

        return alpha_eff, mu_eff, gamma_eff

    # -----------------------------
    # RSB: single spectral run callback
    # -----------------------------
    def run_rsb_single(event):
        nonlocal last_rsb_stats, last_rsb_seed, tri_obs

        base_alpha = float(s_alpha.val)
        seed = int(s_seed.val)

        # Map TriOcta state into RSB params
        alpha_eff, mu_eff, gamma_eff = tri_to_rsb_params(tri_obs, base_alpha)

        params = RSBParams(
            kappa_L=0.02,
            kappa_S=0.3,
            mu=mu_eff,
            gamma=gamma_eff,
            eta=0.005,
            alpha=alpha_eff,
        )

        # Use the helper so diagnostics are consistent with run_sim.py
        psi_hist, stats = run_rsb_once(params, n_steps=300, seed=seed)

        # Remember last RSB stats + seed for the seed-info button
        last_rsb_stats = stats
        last_rsb_seed = seed

        # Nicely formatted multi-line regime summary for the overlay
        summary = format_regime_summary(stats)

        # Update overlay text in figure margin
        rsb_text.set_text(
            "RSB single run\n"
            f"α_slider = {base_alpha:.2f}, α_eff = {alpha_eff:.2f}\n"
            f"seed = {seed}\n" + summary
        )
        fig.canvas.draw_idle()

        # RSB plots
        fig1, ax1 = plot_spectral_band_evolution(psi_hist, params)
        fig2, ax2 = plot_final_spectral_energy(psi_hist, params)
        fig3, axes3 = plot_spectral_entropy_and_dom_band(stats)
        fig_v, ax_v = plot_recursive_velocity(stats)
        
        fig1.show()
        fig2.show()
        fig3.show()
        fig_v.show()

        # Console log for the terminal
        label = stats.get("meta_label") or stats.get("label", "?")
        print(f"[RSB UI] α_slider={base_alpha:.3f}, α_eff={alpha_eff:.3f}, seed={seed} → regime={label}")
        print(summary)

    btn_rsb_single.on_clicked(run_rsb_single)

    # -----------------------------
    # RSB: multi-α timeseries callback
    # -----------------------------
    def run_rsb_multi(event):
        base_params = RSBParams(
            kappa_L=0.02,
            kappa_S=0.3,
            mu=0.6,
            gamma=0.2,
            eta=0.005,
            alpha=0.0,
        )

        alpha_center = float(s_alpha.val)
        alpha_list = sorted(set([0.0, 0.3, 0.6, 0.8, alpha_center]))

        fig_ts, axes_ts = plot_multi_alpha_timeseries(
            base_params=base_params,
            alpha_list=alpha_list,
            n_steps=300,
            seed=0,
        )
        fig_ts.show()

        # Overlay just records that we did an α sweep
        rsb_text.set_text(f"RSB: α-sweep (center α={alpha_center:.2f})")
        fig.canvas.draw_idle()

    btn_rsb_multi.on_clicked(run_rsb_multi)

    def show_rsb_seed_info(event):
        nonlocal last_rsb_stats, last_rsb_seed

        if last_rsb_stats is None:
            print("[RSB UI] No RSB run yet. Press 'RSB: single run' first.")
            rsb_text.set_text("RSB: no single run yet")
            fig.canvas.draw_idle()
            return

        # Build the numeric summary for the current seed/trajectory
        summary_dict = summarize_rsb_seed(
            last_rsb_stats,
            t=None,           # use implicit t = 0..T-1
            frac=0.10,        # 10% collapse threshold
            seed=last_rsb_seed,
        )
        msg = format_rsb_seed_summary(summary_dict)

        # Print full info to the console
        print(msg)

        # Optional: brief note in the overlay (to show that it was updated)
        rsb_text.set_text(
            f"RSB seed info\n"
            f"seed={summary_dict.get('seed', 'N/A')}, "
            f"H(0)→H(T)={summary_dict.get('H0', None):.3f}→{summary_dict.get('HT', None):.3f}, "
            f"m₀(T)={summary_dict.get('m0_final', None)}"
        )
        fig.canvas.draw_idle()

    btn_seed.on_clicked(show_rsb_seed_info)

    # -----------------------------
    # Launch UI (single event loop)
    # -----------------------------
    plt.show()


if __name__ == "__main__":
    launch_ui()