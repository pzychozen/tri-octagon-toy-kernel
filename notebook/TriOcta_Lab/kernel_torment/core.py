"""Ordered core mutations recovered in Phase-1A, sections 5, 6, 9 and 12.

No input repair, initial readout refresh, hidden state or readout feedback.
"""

import numpy as np

from .params import CycleConfig, ModelParams
from .state import ModelState


def apply_phase_triad_sync(Omega, lambda_phase):
    """Simultaneous harmonic-3 synchronization, retaining NumPy angle semantics."""
    if lambda_phase == 0.0:
        return Omega
    Omega = np.asarray(Omega, dtype=np.complex128).reshape(3)
    r = np.abs(Omega)
    phi = np.angle(Omega)
    d = phi[None, :] - phi[:, None]
    delta_phi = lambda_phase * np.sum(np.sin(3.0 * d), axis=1)
    phi_new = phi + delta_phi
    return r * np.exp(1j * phi_new)


def compute_cycle_stage(kappa: float, config: CycleConfig) -> int:
    return int(np.sum(kappa > config.kappa_thresholds))


def map_identity_state(stage: int, z: float, num_states: int = 9) -> int:
    if z > 0:
        offset = 1
    elif z < 0:
        offset = 2
    else:
        offset = 0
    return (3 * stage + offset) % num_states


class TriOctaPhaseLockModel:
    """Small mutable model; mutators update the supplied state and return None."""

    def __init__(self, params: ModelParams):
        self.p = params
        self.L = np.array([[-2, 1, 1], [1, -2, 1], [1, 1, -2]], dtype=float)

    def phase_lock_step(self, state: ModelState, g_override=None) -> None:
        Omega = state.Omega
        eps = self.p.eps
        g = self.p.g if g_override is None else float(g_override)
        k_vals = self.p.k_vals
        delta = self.p.delta_vals
        nonlinear = eps * Omega * (k_vals - np.abs(Omega) ** 2)
        coupling = g * self.L.dot(Omega)
        Omega_next = Omega + nonlinear + delta + coupling
        Omega_next = apply_phase_triad_sync(
            Omega_next, getattr(self.p, "lambda_phase", 0.0)
        )
        sigma = float(getattr(self.p, "omega_noise_sigma", 0.0) or 0.0)
        if sigma > 0.0:
            noise = np.random.standard_normal(3) + 1j * np.random.standard_normal(3)
            Omega_next = Omega_next + sigma * noise.astype(np.complex128)
        state.Omega = Omega_next

    def advance_phi(self, state: ModelState) -> None:
        state.phi_index = (state.phi_index + self.p.phi_step_per_iter) % self.p.d24_steps

    def update_z(self, state: ModelState, theta_lock_override=None) -> None:
        kappa = state.kappa()
        rho = kappa / (1.0 + kappa)
        theta = 2.0 * np.pi * state.phi_index / self.p.d24_steps
        lam = self.p.lambda_vp
        gamma = self.p.gamma
        theta_lock = self.p.theta_lock if theta_lock_override is None else float(theta_lock_override)
        z = lam * rho * np.cos(3.0 * (theta - theta_lock)) * np.exp(-gamma * state.t)
        state.z = float(z)
        phi = theta
        Z_macro = np.array(
            [float(z * np.cos(phi)), float(z * np.sin(phi)), float(z)], dtype=float
        )
        state.Z_macro[:] = Z_macro
        O1, O2, O3 = state.Omega
        Z_chiral = np.array(
            [float(np.imag(np.conj(O2) * O3)),
             float(np.imag(np.conj(O3) * O1)),
             float(np.imag(np.conj(O1) * O2))], dtype=float
        )
        state.Z_chiral[:] = Z_chiral
        alpha = self.p.z_alpha
        beta = self.p.z_beta
        Z_vec = alpha * Z_macro + beta * Z_chiral
        state.Z_vec[:] = Z_vec

    def update_cycle_stage(self, state: ModelState) -> None:
        kappa = state.kappa()
        state.cycle_stage = compute_cycle_stage(kappa, self.p.cycle_config)

    def update_identity_state(self, state: ModelState) -> None:
        state.identity_state = map_identity_state(
            stage=state.cycle_stage, z=state.z, num_states=9
        )

    def step(self, state: ModelState, dt=0.1, *, g_override=None, theta_lock_override=None) -> None:
        self.phase_lock_step(state, g_override=g_override)
        self.advance_phi(state)
        state.t += dt
        state.step += 1
        self.update_z(state, theta_lock_override=theta_lock_override)
        self.update_cycle_stage(state)
        self.update_identity_state(state)
