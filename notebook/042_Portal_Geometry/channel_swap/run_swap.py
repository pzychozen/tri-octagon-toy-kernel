"""One 0<->2 permutation of complete values at the Research 042 mask-2 reset."""
import csv
from copy import deepcopy
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
CARRIER = HERE.parent / "carrier_study"
sys.path.insert(0, str(CARRIER))
from experiment import DONORS, RECEIVERS, S, combine, make_pair, write_states, trajectory, free
from validation import D2, B2

GRIDS = {"original": (DONORS, RECEIVERS), "fresh": (D2, B2)}
READ = [4, 1, 0]   # ln(r2/r0), J_eff, z_mem in experiment.sample


def check_first_step(pair, twin, z):
    # Explicitly test F(Pz)-P F(z) in the unmodified engine.
    engine = pair.engine_B
    assert np.array_equal(engine.k_vals, [1., 1.08, 1.24])
    assert (engine.eps, engine.g, engine.lambda_phase) == (.05, .2, .001)
    a, b = deepcopy(twin), deepcopy(twin)
    a.Omega, b.Omega = z.copy(), z[::-1].copy()
    assert abs(a.kappa-b.kappa) < 1e-15 and abs(a.jeff-b.jeff) < 5e-16
    free(pair, a)
    free(pair, b)
    prediction = .012 * np.array([-z[2], 0j, z[0]])
    residual = np.max(abs((b.Omega-a.Omega[::-1])-prediction))
    assert residual < 2e-15
    return residual


def grid(name):
    donors, receivers = GRIDS[name]
    params, cuts, diff, raw, errors = [], [], [], [], []
    for donor in donors:
        for receiver in receivers:
            q = make_pair(donor, receiver)
            for delay in range(4):
                twin = write_states(q, 0)[64]
                y = twin.Omega
                def follow(z):
                    # Each run has its own copy of the same no-turn scalar state.
                    return trajectory(q, twin, z.copy())[:, READ]
                t0, tp = follow(y), follow(y[::-1])
                errors.append(check_first_step(q, twin, y))
                for bit in [-1, 1]:
                    x = write_states(q, bit)[64].Omega
                    b = combine(x, y, S)
                    errors.append(check_first_step(q, twin, b))
                    params.append([donor, receiver, delay, bit])
                    cuts.append([x, y])
                    diff.append([follow(b)-t0, follow(b[::-1])-tp])
                    raw.append(tp-t0)
                q.step()
    params, cuts, diff, raw = map(np.array, (params, cuts, diff, raw))
    assert diff.shape == (96, 2, 257, 3) and np.isfinite(diff).all() and np.isfinite(raw).all()
    assert np.max(abs(diff[:, 0, 0, 0]+diff[:, 1, 0, 0])) < 1e-15
    assert np.max(abs(diff[:, 0, 0, 1]-diff[:, 1, 0, 1])) < 5e-16
    assert not np.any(diff[:, :, 0, 2]) and not np.any(raw[:, 0, 2])
    assert np.array_equal(raw[::2], raw[1::2])
    if name == "original":
        with np.load(CARRIER/"traces.npz") as f:
            assert np.array_equal(cuts, f["original"][:, :2])
            assert np.array_equal(diff[:, 0], f["delta"][:, S][:, :, READ])
    else:
        with (CARRIER/"fresh.csv").open() as f:
            prior = list(csv.DictReader(f))
        for lag in (23, 64):
            assert np.array_equal(diff[:, 0, lag, 2], [float(r[f"shape{lag}"]) for r in prior])
    np.savez_compressed(HERE/(name+".npz"), params=params, cuts=cuts, diff=diff, raw=raw)
    print(name, "baseline reproduced. Max step identity residual", max(errors), flush=True)
    print("tick  median original, swapped, change in J and M times turn sign | median raw twin J and M")
    for t in [0, 1, 2, 3, 5, 10, 21, 23, 64, 138, 256]:
        a, b = diff[:, 0, t, 1:], diff[:, 1, t, 1:]
        signals = np.hstack((a,b,b-a))*params[:, 3,None]
        print(t, np.median(signals, axis=0), np.median(raw[::2,t,1:], axis=0), flush=True)
    return diff


if __name__ == "__main__":
    original = grid("original")
    if np.max(abs(original[:, 1, :, 2]-original[:, 0, :, 2])) > 1e-15:
        grid("fresh")
