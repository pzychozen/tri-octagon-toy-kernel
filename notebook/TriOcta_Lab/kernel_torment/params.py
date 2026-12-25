"""Only the fourteen parameters consumed by the recovered core."""

from dataclasses import dataclass, field
import math

import numpy as np


def default_k_triplet() -> np.ndarray:
    """Historical argument-free theta-scaled factory; no alternate modes."""
    def theta_value(a, b):
        return abs(a / b - b / a) / math.sqrt(a * b)

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    h1 = theta_value(math.sqrt(3.0), phi)
    h2 = theta_value(math.pi, math.e)
    h3 = theta_value(phi, math.e)
    base = h1 if h1 != 0.0 else 1.0
    return np.array([h1 / base, h2 / base, h3 / base], dtype=float)


@dataclass
class CycleConfig:
    kappa_thresholds: np.ndarray


@dataclass
class ModelParams:
    eps: float = 0.05
    g: float = 0.2
    k_vals: np.ndarray = field(default_factory=default_k_triplet)
    delta_vals: np.ndarray = field(default_factory=lambda: np.zeros(3, dtype=complex))
    d24_steps: int = 12
    phi_step_per_iter: int = 1
    lambda_phase: float = 0.001
    lambda_vp: float = 0.618
    gamma: float = 0.577
    theta_lock: float = 0.244
    omega_noise_sigma: float = 0.0
    z_alpha: float = 1.0
    z_beta: float = 0.5
    kappa_thresholds: np.ndarray = field(
        default_factory=lambda: np.array([0.2, 0.5, 0.9, 1.3, 1.8, 2.3])
    )

    @property
    def cycle_config(self) -> CycleConfig:
        return CycleConfig(kappa_thresholds=self.kappa_thresholds)
