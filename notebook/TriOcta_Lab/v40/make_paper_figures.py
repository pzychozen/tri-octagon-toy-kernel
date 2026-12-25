import pandas as pd
import matplotlib.pyplot as plt
import numpy as np

# ---------- Figure 1 ----------
df = pd.read_csv("fig1_g_phase.csv")
plt.figure()
plt.plot(df["g"], df["t_last_vrec_ge_0.8"], "o-")
plt.xlabel("g")
plt.ylabel(r"$t_{\mathrm{plastic}}$")
plt.title("Plasticity window vs g")
plt.tight_layout()
plt.savefig("fig_g_phase_shelf.pdf")
plt.close()

# ---------- Figure 2 ----------
df = pd.read_csv("fig2_eps_scaling_seedA.csv")
x = df["eps"]
y = df["t_last_vrec_ge_0.8"]

plt.figure()
plt.loglog(x, y, "o", label="data")
m, b = np.polyfit(np.log(x), np.log(y), 1)
plt.loglog(x, np.exp(b) * x**m, "--", label=f"fit p={-m:.3f}")
plt.xlabel(r"$\varepsilon$")
plt.ylabel(r"$T(\varepsilon)$")
plt.legend()
plt.tight_layout()
plt.savefig("fig_eps_scaling_loglog_seedA.pdf")
plt.close()

# ---------- Figure 3 ----------
dfA = pd.read_csv("fig2_eps_scaling_seedA.csv")
dfB = pd.read_csv("fig3_eps_scaling_seedB.csv")

plt.figure()
plt.loglog(dfA["eps"], dfA["t_last_vrec_ge_0.8"], "o", label="seed A")
plt.loglog(dfB["eps"], dfB["t_last_vrec_ge_0.8"], "s", label="seed B")
plt.xlabel(r"$\varepsilon$")
plt.ylabel(r"$T(\varepsilon)$")
plt.legend()
plt.tight_layout()
plt.savefig("fig_eps_scaling_loglog_two_seeds.pdf")
plt.close()
