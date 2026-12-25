"""Caller-owned mutable state; preserve historical construction and aliasing."""

from dataclasses import dataclass, field

import numpy as np


@dataclass
class ModelState:
    Omega: np.ndarray
    phi_index: int = 0
    cycle_stage: int = 0
    identity_state: int = 0
    z: float = 0.0
    Z_macro: np.ndarray = field(default_factory=lambda: np.zeros(3, dtype=float))
    Z_chiral: np.ndarray = field(default_factory=lambda: np.zeros(3, dtype=float))
    Z_vec: np.ndarray = field(default_factory=lambda: np.zeros(3, dtype=float))
    z_mem: float = 0.0
    t: float = 0.0
    step: int = 0

    def kappa(self) -> float:
        return float(np.linalg.norm(self.Omega))
