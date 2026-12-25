# spectral_viz.py
# ======================================================
# Helpers to visualize spectral band energies E_m(t)
# from an RSB psi history.
# ======================================================

import numpy as np
import matplotlib.pyplot as plt

def compute_spectral_entropy_series(
    E_t_m: np.ndarray,
    eps: float = 1e-12,
    log_base: float = 2.0,
) -> np.ndarray:
    """
    Compute spectral Shannon entropy H(t) from spectral energy E_t_m.

    E_t_m : array of shape (T, M)
        Spectral energy per time step t and phase index m.

    Returns
    -------
    H : array of shape (T,)
        Spectral entropy at each time step.
        H = -sum_m p_m(t) log_base p_m(t), where p_m is normalized energy.
    """
    E = np.asarray(E_t_m, dtype=float)
    # Ensure non-negative
    E[E < 0.0] = 0.0

    # Total energy per time
    S = E.sum(axis=1, keepdims=True)

    T, M = E.shape
    H = np.zeros(T, dtype=float)

    # Only times with nonzero total energy are meaningful
    valid = (S[:, 0] > 0.0)
    if not np.any(valid):
        return H

    # Normalize to probabilities
    P = np.zeros_like(E)
    P[valid, :] = E[valid, :] / S[valid, :]

    # Clip to avoid log(0)
    P_clipped = np.clip(P[valid, :], eps, 1.0)
    log_p = np.log(P_clipped)
    if log_base is not None and log_base != np.e:
        log_p /= np.log(log_base)

    H[valid] = -(P_clipped * log_p).sum(axis=1)

    return H

def plot_spectral_entropy_series(
    E_t_m: np.ndarray,
    ax: plt.Axes | None = None,
    log_base: float = 2.0,
    title: str | None = "Spectral entropy timeline",
    label: str | None = None,
):
    """
    Plot H(t) from a precomputed E_t_m array.

    Parameters
    ----------
    E_t_m : np.ndarray, shape (T, M)
        Spectral energy per time step and phase index.
    ax : matplotlib Axes or None
        Axis to draw on; if None, create a new figure.
    log_base : float
        Logarithm base for entropy.
    title : str or None
        Optional title.
    label : str or None
        Optional legend label for this curve.
    """
    H = compute_spectral_entropy_series(E_t_m, log_base=log_base)
    t = np.arange(E_t_m.shape[0])

    if ax is None:
        fig, ax = plt.subplots()

    if label is not None:
        ax.plot(t, H, label=label)
        ax.legend()
    else:
        ax.plot(t, H)

    ax.set_xlabel("time step")
    ax.set_ylabel(f"H(t) [log base {log_base}]")
    if title is not None:
        ax.set_title(title)

    return ax, H

def compute_spectral_energy_series(psi_hist):
    """
    psi_hist: array-like, shape (T, C, M, H)
        Time series of psi snapshots from RSBModel.run.

    Returns:
        E_tm: np.ndarray, shape (T, M)
            Spectral energy per phase index m over time.
            E_tm[t, m] = sum_{c, h} |psi[t, c, m, h]|^2
    """
    psi_hist = np.asarray(psi_hist)
    if psi_hist.ndim != 4:
        raise ValueError(f"Expected psi_hist with shape (T, C, M, H), got {psi_hist.shape}")

    # |psi|^2 and sum over components C and spatial index H
    # axes: T(0), C(1), M(2), H(3)
    E_tm = np.sum(np.abs(psi_hist) ** 2, axis=(1, 3))  # -> (T, M)
    return E_tm


def plot_spectral_waterfall(
    E_tm,
    t_vals=None,
    title=None,
    log_scale=True,
    ax=None,
):
    """
    Plot a time–phase waterfall of spectral energy.

    E_tm   : array, shape (T, M)
    t_vals : optional time axis (length T).
    title  : optional title string.
    log_scale : if True, show log10(E_m(t)).

    If ax is None, a new figure/axes is created and returned.
    If ax is provided, the plot is drawn into that axes.
    """
    E_tm = np.asarray(E_tm)
    T, M = E_tm.shape

    if t_vals is None:
        t_vals = np.arange(T)

    # Decide whether we own the figure or are drawing into an existing ax
    own_fig = ax is None
    if own_fig:
        fig, ax = plt.subplots()
    else:
        fig = ax.figure

    if log_scale:
        Z = np.log10(E_tm + 1e-12)
    else:
        Z = E_tm

    im = ax.imshow(
        Z.T,
        origin="lower",
        aspect="auto",
        extent=[t_vals[0], t_vals[-1], 0, M - 1],
    )

    ax.set_xlabel("time step")
    ax.set_ylabel("phase index m")

    if title is not None:
        ax.set_title(title)

    cbar_label = r"$\log_{10} E_m(t)$" if log_scale else r"$E_m(t)$"
    fig.colorbar(im, ax=ax, label=cbar_label)

    if own_fig:
        fig.tight_layout()

    return fig, ax

def plot_final_spectrum(E_tm, title=None, ax=None):
    """
    Convenience helper: plot the *final-time* spectrum E_m(T-1)
    as a simple bar plot.

    E_tm : np.ndarray, shape (T, M)

    If ax is None, a new figure/axes is created and returned.
    If ax is provided, the plot is drawn into that axes.
    """
    E_tm = np.asarray(E_tm)
    T, M = E_tm.shape
    E_final = E_tm[-1]

    m_idx = np.arange(M)

    own_fig = ax is None
    if own_fig:
        fig, ax = plt.subplots()
    else:
        fig = ax.figure

    ax.bar(m_idx, E_final)
    ax.set_xlabel("phase index m")
    ax.set_ylabel(r"$E_m(T_{\mathrm{final}})$")

    if title is not None:
        ax.set_title(title)

    if own_fig:
        fig.tight_layout()

    return fig, ax

def compute_dominant_band_series(E_t_m: np.ndarray) -> np.ndarray:
    """Return the index of the dominant spectral band m*(t) for each time step.

    Parameters
    ----------
    E_t_m : np.ndarray
        Array of shape (T, M) with spectral energy per band over time.

    Returns
    -------
    np.ndarray
        Integer array of shape (T,) with the dominant band index at each time.
    """
    E_t_m = np.asarray(E_t_m)
    if E_t_m.ndim != 2:
        raise ValueError(f"Expected E_t_m with shape (T, M), got {E_t_m.shape}")
    return np.argmax(E_t_m, axis=1)

def plot_dominant_band_series(
    dom_band_series: np.ndarray,
    ax: plt.Axes | None = None,
    label: str | None = None,
    title: str | None = None,
):
    """Plot the dominant spectral band index m*(t) as a function of time.

    This is a thin wrapper around a step plot. It does not assume anything
    about RSB specifically – any engine that gives a dominant-band series
    can use it.

    Parameters
    ----------
    dom_band_series : np.ndarray
        Integer array of shape (T,) with the dominant band index at each step.
    ax : matplotlib.axes.Axes, optional
        Existing axes to draw on. If None, a new figure/axes is created.
    label : str, optional
        Optional label for use in legends (e.g. to distinguish different α).
    title : str, optional
        Optional title for the axes.

    Returns
    -------
    fig, ax
        The figure and axes used for plotting.
    """
    dom_band_series = np.asarray(dom_band_series)
    T = dom_band_series.shape[0]
    t = np.arange(T)

    if ax is None:
        fig, ax = plt.subplots()
    else:
        fig = ax.figure

    # Piecewise-constant steps as bands switch.
    ax.step(t, dom_band_series, where="post", label=label)

    ax.set_xlabel("time step")
    ax.set_ylabel("dominant band index $m^*(t)$")

    if title is not None:
        ax.set_title(title)

    fig.tight_layout()
    return fig, ax
