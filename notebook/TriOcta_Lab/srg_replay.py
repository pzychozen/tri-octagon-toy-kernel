"""Historical November 2025 SRG. Separate transfer clock and no native update.

The ordered basis is (0+, 1+, 2+, 0-, 1-, 2-). Keep the raw state through
all stages. Only the displayed weights use a normalized copy.
"""
import csv
import json
from pathlib import Path

import numpy as np

from catalog import validate

STAGES = ("Input", "RPCO", "Flip", "TGMO", "REFU")
FIXED = dict(lambda_c=.618, gamma=.577, eta=.423, clock_fraction=.244)
F0 = np.ones(3)/np.sqrt(3)
OMEGA = complex(-.5, np.sqrt(3)/2)
Z = np.array([1, OMEGA.conjugate(), OMEGA])
# Column order follows the optical screen at x=1, y=0, 550 nm.
# Center=f0, face A=f2, face B=f1. Power is summed across helicities.
DETECTOR = np.column_stack([F0, F0*Z, F0*Z.conj()])
P = np.outer(F0, F0)
C = (1-FIXED["lambda_c"])*np.eye(3) + FIXED["lambda_c"]*P
R = np.exp(FIXED["gamma"])*P + np.exp(-FIXED["eta"])*(np.eye(3)-P)
BETA = np.pi*FIXED["clock_fraction"]
PHASE = np.exp(2j*BETA*np.array([-1, 1]))[:, None]*Z


def initial(launch, sector):
    choices = {"Corridor 0": [1, 0, 0], "Corridor 1": [0, 1, 0], "Corridor 2": [0, 0, 1],
               "Balanced": F0, "Phase -120": F0*Z, "Phase +120": F0*Z.conj()}
    psi = np.zeros((2, 3), dtype=complex)
    psi[0 if sector=="Positive" else 1] = choices[launch]
    return psi


def stages(psi, flip):
    compressed = psi @ C.T
    mixed = (np.cos(BETA)*compressed - 1j*np.sin(BETA)*compressed[::-1]) if flip else compressed
    phase = mixed*PHASE
    return np.stack([psi, compressed, mixed, phase, phase @ R.T])


def trace(start, steps, flip, half_life):
    # One initial frame followed by the four stage outputs of every step.
    states = np.empty((1+4*steps, 2, 3), dtype=complex)
    states[0] = start
    for i in range(0, 4*steps, 4):
        states[i+1:i+5] = stages(states[i], flip)[1:]
    norm = np.linalg.norm(states, axis=(1, 2))
    if not np.isfinite(norm).all() or np.any(norm == 0):
        raise ValueError("A nonzero finite state is required throughout the replay.")
    unit = states/norm[:, None, None]
    weights = abs(unit)**2
    modes = (abs(unit @ DETECTOR)**2).sum(axis=1)
    # A separate indicator of recent core visits. Only completed transfers
    # enter this average. It never propagates back into the transfer.
    memory = np.zeros(steps+1)
    a = 2**(-1/half_life)
    for n in range(1, steps+1):
        memory[n] = a*memory[n-1] + (1-a)*modes[n*4, 0]
    return dict(norm=norm.tolist(), real=states.real.reshape(-1, 6).tolist(),
                imag=states.imag.reshape(-1, 6).tolist(), weight=weights.reshape(-1, 6).tolist(),
                helicity=weights.sum(axis=2).tolist(), corridor=weights.sum(axis=1).tolist(),
                modes=modes.tolist(), memory=memory.tolist())


def replay(raw):
    p = validate("srg", raw)
    psi = initial(p["launch"], p["sector"])
    return dict(params=p, constants=FIXED, stages=STAGES,
                on=trace(psi, p["steps"], True, p["half_life"]),
                off=trace(psi, p["steps"], False, p["half_life"]))


def save(params, dest=Path(".")):
    data = replay(params)
    (dest/"srg.json").write_text(json.dumps(data, separators=(",", ":"), allow_nan=False), encoding="utf8")
    with (dest/"summary.csv").open("w", encoding="utf8", newline="") as f:
        out = csv.writer(f)
        out.writerow("step plus_on plus_off minus_on minus_off k0 k1 k2 center face_A face_B raw_norm memory".split())
        for n, h in enumerate(data["on"]["memory"]):
            i = 4*n
            on, off = data["on"], data["off"]
            out.writerow([n, on["helicity"][i][0], off["helicity"][i][0], on["helicity"][i][1],
                          off["helicity"][i][1], *on["corridor"][i], *on["modes"][i], on["norm"][i], h])
    labels = ("0_plus", "1_plus", "2_plus", "0_minus", "1_minus", "2_minus")
    with (dest/"stages.csv").open("w", encoding="utf8", newline="") as f:
        out = csv.writer(f)
        out.writerow("flip step stage raw_norm plus minus k0 k1 k2 center face_A face_B memory_after_step".split()
                     + [key+"_"+v for key in ("power", "real", "imag") for v in labels])
        for mode in ("on", "off"):
            run = data[mode]
            for i, norm in enumerate(run["norm"]):
                n = (i+3)//4
                stage = STAGES[1+(i-1)%4] if i else STAGES[0]
                out.writerow([mode, n, stage, norm, *run["helicity"][i], *run["corridor"][i],
                              *run["modes"][i], run["memory"][n] if i%4==0 else "",
                              *run["weight"][i], *run["real"][i], *run["imag"][i]])
    print("Saved both helicity controls. Shared corridor and Fourier columns in summary.csv use the flip-on data.")
    print("stages.csv contains independent values for each condition. Raw amplitudes retained.")
