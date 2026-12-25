# semantic_diagnostics.py
import numpy as np
import matplotlib.pyplot as plt

from su3_basis import u
from cp_windows import cp_mask_from_phi_indices, default_cp_config


def _get_uxy_path(history):
    """
    Convenience: return (T,3) array of [c_u, c_x, c_y].
    """
    return np.asarray(history["uxy_coords"])  # (T,3)


# ----------------------------------------------------
# 1. Axis alignment diagnostic
# ----------------------------------------------------

def plot_axis_alignment(history):
    """
    Compute and plot alignment of the trajectory with the balanced u-axis.

    alignment(t) = |projection of w(t) onto u| / ||w(t)||

    Values near 1 → mostly along u (balanced).
    Values smaller → more transverse (difference modes active).
    """
    u_vec = u  # from su3_basis, already normalized
    uxy = _get_uxy_path(history)      # actually coordinates (c_u, c_x, c_y)
    # reconstruct w in standard basis: w = B @ coords, but since coords
    # are already in the (u,x,y) basis, alignment is basically |c_u| / norm(coords)
    c_u = uxy[:, 0]
    norms = np.linalg.norm(uxy, axis=1) + 1e-9
    alignment = np.abs(c_u) / norms

    t = history["t"]

    print(f"Axis alignment: mean={alignment.mean():.3f}, "
          f"min={alignment.min():.3f}, max={alignment.max():.3f}")

    plt.figure()
    plt.plot(t, alignment)
    plt.xlabel("time")
    plt.ylabel("u-axis alignment")
    plt.title("Alignment with balanced u-axis over time")
    plt.grid(True)
    plt.show()


# ----------------------------------------------------
# 2. Jump spectrum in SU(3) (u,x,y) basis
# ----------------------------------------------------

def plot_jump_spectrum(history):
    """
    Compute step-wise jump lengths in (u,x,y) embedding:

        Δ_i = ||coords_{i} - coords_{i-1}||

    Plot Δ over time and a histogram.
    Good for spotting 'teleport-like' large jumps.
    """
    uxy = _get_uxy_path(history)
    t = history["t"]

    diffs = np.diff(uxy, axis=0)
    jumps = np.linalg.norm(diffs, axis=1)

    print(f"Jump spectrum: mean={jumps.mean():.4f}, "
          f"max={jumps.max():.4f}")

    # Δ vs time (shift t to midpoints)
    t_mid = 0.5 * (t[1:] + t[:-1])

    plt.figure()
    plt.plot(t_mid, jumps)
    plt.xlabel("time")
    plt.ylabel("jump length Δ")
    plt.title("Step-wise jump length in (u,x,y) space")
    plt.grid(True)

    # histogram
    plt.figure()
    plt.hist(jumps, bins=30)
    plt.xlabel("jump length Δ")
    plt.ylabel("count")
    plt.title("Histogram of jump lengths in (u,x,y) space")
    plt.grid(True)

    plt.show()


# ----------------------------------------------------
# 3. CP vs cycle_stage statistics
# ----------------------------------------------------

def cp_cycle_stats(history):
    """
    Print basic statistics of CP-window hits by cycle_stage, and
    average (kappa,Z) during CP vs non-CP times.
    """
    phi_idx = history["phi_index"]
    stages = history["cycle_stage"]
    kappa = history["kappa"]
    z = history["z"]

    cfg = default_cp_config()
    mask_cp = cp_mask_from_phi_indices(phi_idx, cfg)

    total_steps = len(phi_idx)
    cp_count = int(mask_cp.sum())
    non_count = total_steps - cp_count

    print(f"Total steps: {total_steps}")
    print(f"CP-window hits: {cp_count} ({cp_count/total_steps:.2%})")
    print(f"Non-CP steps : {non_count} ({non_count/total_steps:.2%})")

    # CP vs non-CP averages
    if cp_count > 0:
        print(f"CP-window ⟨kappa⟩ = {kappa[mask_cp].mean():.4f}, "
              f"⟨Z⟩ = {z[mask_cp].mean():.4f}")
    print(f"Non-CP    ⟨kappa⟩ = {kappa[~mask_cp].mean():.4f}, "
          f"⟨Z⟩ = {z[~mask_cp].mean():.4f}")

    # stats by cycle_stage
    unique_stages = np.unique(stages)
    print("\nCP hits by cycle_stage:")
    for s in unique_stages:
        in_stage = (stages == s)
        stage_total = int(in_stage.sum())
        stage_cp = int((mask_cp & in_stage).sum())
        frac = stage_cp / stage_total if stage_total > 0 else 0.0
        print(f"  stage {s}: {stage_cp}/{stage_total} "
              f"({frac:.2%}) CP hits")
