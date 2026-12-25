# generate_golden_refs.py
import json
import numpy as np
from pathlib import Path

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from definitions import compute_recursive_velocity_geom

IN_JSON = "golden/golden_points.json"
OUT_JSON = "golden/golden_refs.json"
Path("golden").mkdir(exist_ok=True)

def scan_to_model_params(p):
    """
    golden_points.json uses scan naming:
      - k3_scale
    ModelParams uses:
      - k_vals (triplet array; we map k3_scale -> [1, 1, k3_scale])
    """
    k3 = float(p["k3_scale"])
    k_vals = np.array([1.0, 1.0, k3], dtype=float)

    return ModelParams(
        eps=float(p["eps"]),
        g=float(p["g"]),
        k_vals=k_vals,
        # everything else uses defaults from ModelParams
    )

def make_initial_state(seed: int):
    """
    Deterministic initial Omega based on seed.
    Keep it small so Mexican-hat term behaves nicely early on.
    """
    rng = np.random.default_rng(int(seed))
    phases = rng.uniform(0.0, 2.0 * np.pi, size=3)
    amps = rng.uniform(0.05, 0.15, size=3)  # small magnitude
    Omega0 = amps * np.exp(1j * phases)

    return ModelState(
        Omega=Omega0.astype(complex),
        phi_index=0,
        cycle_stage=0,
        identity_state=0,
        z=0.0,
        t=0.0,
        step=0,
    )

def run_triocta(p, seed, n_steps=2000):
    params = scan_to_model_params(p)
    model = TriOctaPhaseLockModel(params)

    state = make_initial_state(seed)
    history = model.run(state, n_steps=int(n_steps), dt=float(p["dt"]))
    return history

def tail_stats(x, frac=0.5):
    x = np.asarray(x, dtype=np.float64)
    n = len(x)
    a = x[int((1 - frac) * n):] if n > 10 else x
    return float(np.nanmean(a)), float(np.nanstd(a)), float(np.nanmax(a))

golden_points = json.loads(Path(IN_JSON).read_text(encoding="utf-8"))["points"]
refs = []

for i, p in enumerate(golden_points):
    history = run_triocta(p, seed=p["seed"], n_steps=2000)

    # Compute v_rec (geom)
    vrec = compute_recursive_velocity_geom(history, z_key="Z_total", w_kappa=0.0)
    vmean, vstd, vmax = tail_stats(vrec, frac=0.5)

    # Minimal stability signal: NaNs in Omega history
    omega = np.asarray(history.get("Omega", []))
    has_nan = int(omega.size > 0 and (not np.isfinite(omega).all()))

    # Save a compact time-series bundle
    tag = f"{i:02d}_{p['label']}_seed{p['seed']}"
    npz_path = f"golden/{tag}.npz"

    bundle = {"vrec": np.asarray(vrec, dtype=np.float64)}

    # Save extra series if available in your history dict
    for k in ["kappa", "phi_index", "z", "Z_total", "Z_macro", "Z_chiral", "cycle_stage", "identity_state", "t"]:
        if k in history:
            bundle[k] = np.asarray(history[k])

    np.savez_compressed(npz_path, **bundle)

    refs.append({
        "tag": tag,
        "label": p["label"],
        "seed": int(p["seed"]),
        "params": {k: float(p[k]) for k in ["eps", "g", "k3_scale", "dt"]},
        "summary": {
            "vrec_tail_mean": vmean,
            "vrec_tail_std": vstd,
            "vrec_tail_max": vmax,
            "has_nan": has_nan,
        },
        "npz": npz_path,
    })

Path(OUT_JSON).write_text(json.dumps(refs, indent=2), encoding="utf-8")
print(f"Wrote {OUT_JSON} with {len(refs)} golden references.")
