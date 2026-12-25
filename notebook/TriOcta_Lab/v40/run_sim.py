# run_sim.py  (clean driver / orchestrator)

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from rsb_model import RSBParams, RSBModel
from diagnostics import analyze_rsb_history

from tangent_corridor_analysis import (
    detect_tangent_corridors,
    cluster_delta_kz,
    cp_split_big_delta_events,
)

from analysis_tools import (
    plot_history,
    plot_trajectory_3d,
    plot_torus_trajectory_3d,
    plot_Zvec_trajectory_3d,
    plot_kappa_z_scatter,
    plot_kappa_z_cp_scatter,
    plot_dual_tetra_trajectory,
)

from semantic_diagnostics import (
    plot_axis_alignment,
    plot_jump_spectrum,
    cp_cycle_stats,
)

from physics_sampler import (
    sample_physics_observables,
    summarize_observables,
    plot_phase_and_cp_distributions,
)

from physics_sampler2 import (
    summarize_cp_conditioned_observables,
    plot_flavor_time_series,
    plot_Jeff_vs_time,
    detect_chirality_selection_window,
)

# All the heavy diagnostic helpers now live in diagnostics.py
from diagnostics import (
    run_once,
    run_ic_scan,
    run_corridor_spectroscopy_scan,
    run_long_time_stability_test,
    analyze_Jeff_coupling,
    run_noise_robustness_test,
)


# ------------------------------------------------------------------
# Global toggles for noise level in the console
# ------------------------------------------------------------------
RUN_FULL_SUITE = False      # set True when you want all tests 2–6
VERBOSE_SCANS  = True      # controls printing inside run_ic_scan (and later others if you add flags)

def main():
    # ------------------------------------------------------
    # 0) RSB spectral toy run + regime classification
    # ------------------------------------------------------
    rsb_params = RSBParams()  # you can tweak defaults later
    rsb_model = RSBModel(rsb_params)
    psi_hist = rsb_model.run(n_steps=300, seed=0)

    rsb_stats = analyze_rsb_history(
        psi_hist,
        chan_axis=1,       # psi_hist[n, c, m, h]
        phase_axis=2,
        hel_axis=3,
        dark_channels=(1, 2),
        verbose=True,
    )

    # ------------------------------------------------------
    # 1) Existing 3-node TriOcta toy run + plots
    # ------------------------------------------------------
    k_vals = default_k_triplet(mode="theta_soft", alpha=1.0)
    base_params = ModelParams(
        eps=0.05,
        g=0.20,
        k_vals=k_vals,
    )

    rng = np.random.default_rng(0)
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
    state = ModelState(Omega=Omega0)

    model = TriOctaPhaseLockModel(base_params)
    hist = model.run(state, n_steps=200, dt=0.05)

    print("k_vals used:", base_params.k_vals)
    print("Final kappa:", hist["kappa"][-1])
    print("Final cycle stage:", hist["cycle_stage"][-1])
    print("Final identity state:", hist["identity_state"][-1])

    # Geometry / semantic diagnostics
    plot_history(hist)
    plot_trajectory_3d(hist)
    plot_torus_trajectory_3d(hist, R=2.0, r_max=1.0)
    plot_Zvec_trajectory_3d(hist)
    plot_kappa_z_scatter(hist)
    plot_kappa_z_cp_scatter(hist)
    plot_dual_tetra_trajectory(hist)

    plot_axis_alignment(hist)
    plot_jump_spectrum(hist)
    cp_cycle_stats(hist)

    # ------------------------------------------------------
    # 1) Physics-shaped observables + CP-conditioned views
    # ------------------------------------------------------
    obs = sample_physics_observables(hist)
    summarize_observables(obs)
    plot_phase_and_cp_distributions(obs)

    summarize_cp_conditioned_observables(hist, obs)
    plot_flavor_time_series(hist, obs)
    plot_Jeff_vs_time(hist, obs)
    detect_chirality_selection_window(hist, obs)

    # Tangent corridor alignment + Δ(κ,Z) clustering
    mask_tan, xy, jumpvec, dot = detect_tangent_corridors(hist)
    big_steps_mask, mags = cluster_delta_kz(hist, frac_of_max=0.5)

    # CP vs non-CP inside strong Δ(κ,Z) events (Test 3)
    cp_split_big_delta_events(hist, big_steps_mask, mags)

    # ------------------------------------------------------
    # Optional heavy test suite (2–6)
    # ------------------------------------------------------
    if RUN_FULL_SUITE:
        # 2) Initial-condition robustness (Test 2)
        print("\n\n===== Initial-condition robustness test =====")
        ic_params = ModelParams(
            eps=0.05,
            g=0.20,
            k_vals=default_k_triplet(),
        )
        summaries = run_ic_scan(
            ic_params,
            n_inits=128,
            seed=123,
            verbose=VERBOSE_SCANS,
        )

        # 3) Parameter scans + Jeff–Δ coupling (Test 1 + Jeff test)
        param_grid = [
            {"label": "base",     "eps": 0.05, "g": 0.20},
            {"label": "eps_low",  "eps": 0.04, "g": 0.20},
            {"label": "eps_high", "eps": 0.06, "g": 0.20},
            {"label": "g_low",    "eps": 0.05, "g": 0.15},
            {"label": "g_high",   "eps": 0.05, "g": 0.25},
        ]

        for cfg in param_grid:
            print("\n" + "=" * 60)
            print(f"Running scan case: {cfg['label']}, eps={cfg['eps']}, g={cfg['g']}")
            print("=" * 60)

            scan_params = ModelParams(
                eps=cfg["eps"],
                g=cfg["g"],
                k_vals=default_k_triplet(),
            )

            # run_once: model run + CP views + chirality window + Δ(κ,Z) clustering
            hist_scan, obs_scan, big_mask_scan, mags_scan = run_once(scan_params)

            # Jeff–Δ(κ,Z) coupling diagnostics
            jeff_stats = analyze_Jeff_coupling(hist_scan, obs_scan, big_mask_scan)

            # Quick plateau summary
            J = np.asarray(obs_scan["J_eff"])
            J_plateau = J[-20:].mean()
            J_sign = int(np.sign(J_plateau))

            print(f"J_eff plateau ≈ {J_plateau:.4e}, sign={J_sign}")
            print(
                f"Strong Δ(κ,Z) steps: {big_mask_scan.sum()} / {len(big_mask_scan)} "
                f"({100 * big_mask_scan.sum() / len(big_mask_scan):.1f}%), "
                f"max|Δ|={mags_scan.max():.4e}"
            )

        # 4) Corridor spectroscopy across many ICs (Test 5)
        print("\n\n===== Corridor spectroscopy scan (Test 5) =====")
        corridor_params = ModelParams(
            eps=0.05,
            g=0.20,
            k_vals=default_k_triplet(),
        )
        corridor_stats = run_corridor_spectroscopy_scan(
            corridor_params,
            n_inits=32,   # increase if you want more statistics
            seed=321,
            frac_of_max=0.5,
        )

        # 5) Long-time stability (Test 4)
        print("\n\n===== Long-time stability scan (single long run) =====")
        long_params = ModelParams(
            eps=0.05,
            g=0.20,
            k_vals=default_k_triplet(),
        )
        long_stats = run_long_time_stability_test(
            long_params,
            n_steps=2000,
            dt=0.05,
            seed=1234,
            frac_of_max=0.5,
        )

        # 6) Noise robustness (final test)
        print("\n\n===== Noise robustness test =====")
        noise_params = ModelParams(
            eps=0.05,
            g=0.20,
            k_vals=default_k_triplet(),
        )
        noise_stats = run_noise_robustness_test(
            noise_params,
            n_steps=200,
            dt=0.05,
            noise_sigma_k=0.01,
            noise_sigma_z=0.01,
            noise_sigma_J=0.05,
            frac_of_max=0.5,
        )

    # ------------------------------------------------------
    # Return core objects for external labs (e.g. chirality_lab)
    # ------------------------------------------------------
    return hist, obs, big_steps_mask

if __name__ == "__main__":
    main()
