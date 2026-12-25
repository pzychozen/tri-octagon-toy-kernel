"""Optional diagnostic requested in K2; never imported by the core."""

import numpy as np


def J_eff(Omega) -> float:
    """Im(Omega_1 * conj(Omega_2) * Omega_3), with one-based formula indices."""
    O1, O2, O3 = Omega
    return float(np.imag(O1 * np.conj(O2) * O3))
