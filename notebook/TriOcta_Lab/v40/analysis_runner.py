# analysis_runner.py
import numpy as np
from model_core import TriOctaPhaseLockModel, ModelState
from constants_selector import default_k_triplet
from geometry_embeddings import TorusConfig, history_to_xyz

def run_model(mode="theta_soft", alpha=1.0):
    k_vals = default_k_triplet(mode=mode, alpha=alpha)
    p = ModelParams(k_vals=k_vals)

    rng = np.random.default_rng(0)
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
    state = ModelState(Omega=Omega0)

    model = TriOctaPhaseLockModel(p)
    hist = model.run(state, n_steps=200, dt=0.05)

    return hist, state
