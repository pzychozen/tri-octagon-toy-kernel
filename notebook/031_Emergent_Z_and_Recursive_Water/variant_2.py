import numpy as np
import matplotlib.pyplot as plt

# Variant 2 parameters: low noise / low spatial coupling
N = 200
T = 2000

eta6 = 0.20
eta8 = 0.20

kappa = 0.25
mu = 0.12

eps = 0.00        # no global bias
phi0 = 0.0

lam = 0.05        # weaker spatial coupling
noise_amp = 0.04  # lower noise for long-lived domains

omega = np.random.uniform(-0.1, 0.1, (N, 3))

theta = 2*np.pi*np.random.rand(N, 3)
P_hist = []
theta_hist = []

def delta_p(theta_k, p):
    return 1 - np.cos(p * theta_k)

def classify_regime(theta_i):
    d8 = np.mean(delta_p(theta_i, 8))
    d6 = np.mean(delta_p(theta_i, 6))
    if d8 < eta8 and d6 > eta6:
        return 0
    elif d6 < eta6:
        return 2
    else:
        return 1

def polarity(theta_i, M0=0.3):
    M = np.sum(np.exp(1j * theta_i))
    if np.abs(M) < M0:
        return 0
    return 1 if np.real(M) > 0 else -1

for t in range(T):
    new_theta = np.copy(theta)
    P = np.zeros(N, dtype=int)
    for i in range(N):
        reg = classify_regime(theta[i])
        for k in range(3):
            update = omega[i, k]
            if reg == 0:
                update += kappa * np.sum(np.sin(theta[i] - theta[i, k]))
            if reg == 2:
                update += mu * np.sin(6 * theta[i, k])
            update += eps * np.sin(theta[i, k] - phi0)

            left = theta[(i - 1) % N, k]
            right = theta[(i + 1) % N, k]
            update += lam * (np.sin(left - theta[i, k]) +
                             np.sin(right - theta[i, k]))

            update += noise_amp * np.random.randn()
            new_theta[i, k] += update

        P[i] = polarity(new_theta[i])

    theta = new_theta % (2 * np.pi)
    P_hist.append(P.copy())
    theta_hist.append(theta.copy())

P_hist = np.array(P_hist)

plt.figure(figsize=(10,4))
plt.imshow(P_hist.T, aspect='auto', cmap='bwr', interpolation='nearest')
plt.colorbar(label="Polarity P")
plt.xlabel("Time step")
plt.ylabel("Domain index")
plt.title("Variant 2 — Low Noise / Low Spatial Coupling (Long-Lived Competing Domains)")
plt.show()
