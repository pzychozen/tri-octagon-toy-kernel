"""November 2025 water scripts. Two synchronous periodic rings, paired random stream."""
import csv
import json
from pathlib import Path

import numpy as np

PRESETS = {
    "Low noise": dict(script="variant_2.py", domains=200, steps=2000, noise=.04, coupling=.05, bias=0.),
    "High noise": dict(script="variant_1.py", domains=200, steps=1500, noise=.15, coupling=.07, bias=0.),
    "Biased": dict(script="polarity_over_time.py", domains=100, steps=1000, noise=.08, coupling=.15, bias=.05),
}
RULES = ("Historical", "Restoring")


def deviations(x):
    return ((1 - np.cos(6*x)).mean(-1), (1 - np.cos(8*x)).mean(-1))


def evolve(params):
    """First index = +0.12, −0.12. Preserve script order and the legacy NumPy RNG."""
    p = PRESETS[params["preset"]]
    rng = np.random.RandomState(params["seed"])
    shape = (p["domains"], 3)
    omega = rng.uniform(-.1, .1, shape)
    initial = 2*np.pi*rng.rand(*shape)
    x = np.stack([initial, initial])
    hist = np.empty((2, p["steps"], *shape), dtype="<f8")
    mu = np.array([.12, -.12])[:, None, None]
    for step in range(p["steps"]):
        d6, d8 = deviations(x)
        tri = (d8 < .20) & (d6 > .20)
        hexagon = d6 < .20
        delta = np.broadcast_to(omega, x.shape).copy()
        if tri.any():
            u = x[tri]
            delta[tri] += .25*np.sin(u[:, None, :] - u[:, :, None]).sum(-1)
        delta += np.where(hexagon[..., None], mu*np.sin(6*x), 0.)
        delta += p["bias"]*np.sin(x)
        delta += p["coupling"]*(np.sin(np.roll(x, 1, axis=1)-x) + np.sin(np.roll(x, -1, axis=1)-x))
        delta += p["noise"]*rng.randn(*shape)
        x = (x + delta) % (2*np.pi)
        hist[:, step] = x
    return hist


def analyze(x, rule, rows):
    """Classify recorded (post-update) samples. Report changes between nonzero signs."""
    z = np.exp(1j*x)
    m = z.sum(-1)
    zero = abs(m) < .30
    polarity = np.where(zero, 0, np.where(m.real > 0, 1, -1))
    d6, d8 = deviations(x)
    six = d6 < .20
    eight = (d8 < .20) & (d6 > .20)
    ti, di = np.where(zero)
    u = z[zero]
    s = abs((u**3).mean(-1))
    modes = abs(np.fft.fft(u, axis=-1)/3)**2
    a, b = modes[:, 1], modes[:, 2]
    for j, (t, i) in enumerate(zip(ti, di)):
        rows.writerow([rule, t+1, i, *x[t, i], abs(m[t, i]), s[j], *modes[j], d6[t, i], d8[t, i]])
    direct = (polarity[1:] * polarity[:-1] == -1).sum()
    total = sum((v[1:] * v[:-1] == -1).sum() for v in (col[col != 0] for col in polarity.T))
    return dict(rule=rule, samples=x.shape[0]*x.shape[1], neutral=len(ti), A=int((a>b).sum()),
                B=int((a<b).sum()), min_neutral_S=float(s.min()) if s.size else None,
                min_neutral_peak=float(np.maximum(a,b).min()) if s.size else None,
                negative=int((polarity<0).sum()), positive=int((polarity>0).sum()),
                octagonal=int(eight.sum()), hexagonal=int(six.sum()), middle=int((~(eight|six)).sum()),
                direct=int(direct), via_neutral=int(total-direct))


def save(params, dest=Path(".")):
    print("Replaying the two rings with paired random draws", flush=True)
    hist = evolve(params)
    np.save(dest/"angles.npy", hist, allow_pickle=False)
    meta = dict(**params, **PRESETS[params["preset"]], rules=list(RULES),
                axes=["rule", "update", "domain", "phase"], dtype="<f8",
                samples="post-update, radians, update 1 at index 0", shape=list(hist.shape),
                header=(dest/"angles.npy").stat().st_size-hist.nbytes,
                numpy=np.__version__, rng="RandomState MT19937", mu=[.12, -.12],
                kappa=.25, eta6=.20, eta8=.20, neutral_cutoff=.30, phi0=0., drift=[-.1, .1])
    with (dest/"neutral.csv").open("w", encoding="utf8", newline="") as f:
        w = csv.writer(f)
        w.writerow("rule update domain0 theta1 theta2 theta3 M_abs S_abs center A B d6 d8".split())
        meta["summary"] = [analyze(x, name, w) for x, name in zip(hist, RULES)]
    with (dest/"summary.csv").open("w", encoding="utf8", newline="") as f:
        table = csv.DictWriter(f, fieldnames=meta["summary"][0].keys())
        table.writeheader()
        table.writerows(meta["summary"])
    (dest/"water.json").write_text(json.dumps(meta, indent=2, allow_nan=False), encoding="utf8")
    for summary in meta["summary"]:
        print(summary["rule"], summary["neutral"], "neutral samples", flush=True)
