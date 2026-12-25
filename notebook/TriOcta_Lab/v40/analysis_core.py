# analysis_core.py
import numpy as np

def convergence_speed(history):
    """
    Compute approximate dκ/dt magnitude as convergence speed diagnostic.
    Returns time-series of speed values.
    """
    t = history["t"]
    κ = history["kappa"]
    dκ = np.gradient(κ, t)
    return np.abs(dκ)

def scatter_identity_kz(history):
    """
    Build scatter pairs for identity clustering diagnostic: (κ, Z, identity).
    Returns arrays for future plotting.
    """
    return history["kappa"], history["z"], history["identity_state"]
