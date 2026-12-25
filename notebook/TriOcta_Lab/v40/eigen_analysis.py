# eigen_analysis.py
import numpy as np
import matplotlib.pyplot as plt

from model_core import ModelParams
# we only need params (eps, g, k_vals); L we define here to match model_core

def get_laplacian_3node():
    """3-node Laplacian used in the model."""
    return np.array([
        [-2.0,  1.0,  1.0],
        [ 1.0, -2.0,  1.0],
        [ 1.0,  1.0, -2.0],
    ])

def analyze_laplacian():
    """Print and plot eigenvalues/eigenvectors of the bare Laplacian L."""
    L = get_laplacian_3node()
    vals, vecs = np.linalg.eig(L)

    # sort by eigenvalue
    idx = np.argsort(vals)
    vals = vals[idx]
    vecs = vecs[:, idx]

    print("Laplacian L =\n", L)
    print("Eigenvalues of L:", vals)
    print("Eigenvectors (columns):\n", vecs)

    # --- Plot eigenvalues ---
    plt.figure()
    plt.stem(range(3), vals)
    plt.xlabel("mode index")
    plt.ylabel("eigenvalue μ")
    plt.title("Eigenvalues of 3-node Laplacian L")
    plt.grid(True)

    # --- Plot eigenvector components ---
    node_indices = np.arange(1, 4)

    plt.figure()
    for m in range(3):
        plt.plot(node_indices, vecs[:, m], marker="o", label=f"mode {m}")
    plt.xlabel("node")
    plt.ylabel("component")
    plt.title("Eigenvectors of L (components at each node)")
    plt.grid(True)
    # no colors specified; legend will use defaults
    plt.legend()

    plt.show()

def jacobian_eigs(params: ModelParams, k_ref: float | None = None):
    """
    Linearized map eigenvalues around symmetric fixed point for a scalar approximation:

        a_{t+1} = a_i + eps * a_i (k_ref - a_i^2) + g * Σ_j L_ij a_j

    Linearization at a* = sqrt(k_ref) gives:

        δa_{t+1} = [(1 - 2*eps*k_ref) I + g L] δa

    So eigenvalues are:
        λ_mode = (1 - 2*eps*k_ref) + g * μ_mode,
    where μ_mode are eigenvalues of L.
    """
    if k_ref is None:
        k_ref = float(np.mean(params.k_vals))

    eps = params.eps
    g = params.g

    L = get_laplacian_3node()
    mu, U = np.linalg.eig(L)

    base = 1.0 - 2.0 * eps * k_ref
    lambdas = base + g * mu

    # sort for nice printing
    idx = np.argsort(mu)
    mu = mu[idx]
    lambdas = lambdas[idx]

    print(f"\nUsing k_ref = {k_ref:.4f}, eps = {eps}, g = {g}")
    print("Laplacian eigenvalues μ:", mu)
    print("Linearized map eigenvalues λ = base + g*μ:", lambdas)

    # --- Plot λ vs μ ---
    plt.figure()
    plt.scatter(mu, lambdas)
    for i in range(len(mu)):
        plt.text(mu[i], lambdas[i], f" {i}")
    plt.xlabel("μ (eigenvalues of L)")
    plt.ylabel("λ (eigenvalues of linearized map)")
    plt.title("Linearized eigenvalues vs Laplacian eigenvalues")
    plt.grid(True)

    plt.show()

if __name__ == "__main__":
    # basic usage: inspect bare Laplacian and linearization
    p = ModelParams()  # uses your current defaults
    analyze_laplacian()
    jacobian_eigs(p)
