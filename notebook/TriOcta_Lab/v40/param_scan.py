# param_scan.py
import numpy as np
import matplotlib.pyplot as plt

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import theta_soft_triplet

def run_for_alpha(alpha: float, n_steps: int = 200, dt: float = 0.05):
    """Run the model once for a given alpha and return final state metrics."""
    k_vals = theta_soft_triplet(alpha=alpha)

    p = ModelParams(k_vals=k_vals)
    rng = np.random.default_rng(0)
    Omega0 = 0.1 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
    state = ModelState(Omega=Omega0)

    model = TriOctaPhaseLockModel(p)
    hist = model.run(state, n_steps=n_steps, dt=dt)

    final_kappa = hist["kappa"][-1]
    final_stage = hist["cycle_stage"][-1]
    final_identity = hist["identity_state"][-1]
    return final_kappa, final_stage, final_identity

def scan_alphas(alpha_values):
    kappas = []
    stages = []
    identities = []
    for a in alpha_values:
        kappa, stage, ident = run_for_alpha(a)
        kappas.append(kappa)
        stages.append(stage)
        identities.append(ident)
        print(f"alpha={a:.3f} -> kappa={kappa:.3f}, stage={stage}, identity={ident}")
    return np.array(kappas), np.array(stages), np.array(identities)

def plot_scan(alpha_values, kappas, stages, identities):
    # κ vs alpha
    plt.figure()
    plt.plot(alpha_values, kappas)
    plt.xlabel("alpha (θ-soft scale)")
    plt.ylabel(r"final $\kappa$")
    plt.title(r"Final $\kappa$ vs alpha")
    plt.grid(True)

    # stage vs alpha
    plt.figure()
    plt.step(alpha_values, stages, where="mid")
    plt.xlabel("alpha")
    plt.ylabel("final cycle_stage")
    plt.title("Final cycle stage vs alpha")
    plt.grid(True)

    # identity vs alpha
    plt.figure()
    plt.step(alpha_values, identities, where="mid")
    plt.xlabel("alpha")
    plt.ylabel("final identity_state")
    plt.title("Final identity state vs alpha")
    plt.grid(True)

    plt.show()

if __name__ == "__main__":
    # try a small range of alpha values
    alphas = np.linspace(0.5, 1.5, 11)
    kappas, stages, identities = scan_alphas(alphas)
    plot_scan(alphas, kappas, stages, identities)
