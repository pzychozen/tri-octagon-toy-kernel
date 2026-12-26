"""Read an added three-axis sign code after unmodified TORMENT steps."""
import json
from pathlib import Path
from multiprocessing import Pool
import sys
import numpy as np

folder = Path(__file__).resolve().parent
lab = folder.parents[2] / "notebook" / "TriOcta_Lab"
sys.path.insert(0, str(lab))
from experiment import initial, default_k_triplet
from kernel_torment import ModelParams, ModelState, TriOctaPhaseLockModel

p = json.loads((lab / "runs/20261224-221506-46baac/result.json").read_text())["params"]
k = default_k_triplet(p["k_mode"], p["k_alpha"])
k[2] *= p["k3_scale"]
params = ModelParams(k_vals=k, **{key:p[key] for key in (
    "eps","g","lambda_phase","lambda_vp","gamma","theta_lock","z_alpha",
    "z_beta","omega_noise_sigma","phi_step_per_iter","d24_steps")})
axes = np.exp(1j*np.deg2rad([90.,210.,330.]))
times = {0,1,2,12,120,4095,4096}

def decode(w, basis):
    projections = (w*basis.conj()).real
    if not np.isfinite(projections).all() or np.min(np.abs(projections)) <= 1e-10:
        return -1
    return int(np.dot(projections > 0, [1,2,4]))

def study(seed):
    rows = []
    model = TriOctaPhaseLockModel(params)
    mag = np.abs(initial(seed, p["initial"]))
    for mask in range(8):
        state = ModelState(axes * mag * [1 if mask & (1 << j) else -1 for j in range(3)])
        for t in range(4097):
            if t:
                model.step(state, dt=p["dt"])
            if t not in times:
                continue
            w = state.Omega
            r = np.exp(1j * (seed % 64) * 2*np.pi/64)
            got = decode(w, axes)
            common = decode(w*r, axes*r)
            assert common == got
            if not t:
                assert got == mask
            rows.append([seed,mask,t,got,common,decode(w*r, axes)])
    return rows

if __name__ == "__main__":
    with Pool(3) as pool:
        data = [r for chunk in pool.map(study,range(15100,15164)) for r in chunk]
    text = "seed,mask,tick,decoded,coRotated,staleReference\n" + "".join(
        ",".join(map(str,row))+"\n" for row in data)
    path = folder / "native.csv"
    if "--write" in sys.argv:
        path.write_text(text, encoding="utf-8", newline="")
    else:
        assert path.read_text(encoding="utf-8") == text
    for t in sorted(times):
        records = [r for r in data if r[2]==t]
        print(t, [sum(r[j]==r[1] for r in records) for j in [3,4,5]], "no read",sum(r[3]<0 for r in records))
