# run_tests.py
import warnings
from collections import Counter
import json
import numpy as np
from pathlib import Path

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from definitions import compute_recursive_velocity_geom, compute_jeff_series, vrec_geom_direction
from physics_sampler import sample_physics_observables
from definitions import vrec_geom_direction, compute_recursive_velocity_geom

REFS_JSON = "golden/golden_refs.json"

def make_initial_state(seed: int):
    """
    MUST match the init you used when generating golden_refs.
    If you change it there, change it here too.
    """
    rng = np.random.default_rng(int(seed))
    phases = rng.uniform(0.0, 2.0 * np.pi, size=3)
    amps = rng.uniform(0.05, 0.15, size=3)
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

def params_from_ref(p):
    """
    golden_refs.json stores scan-space params with k3_scale and dt.
    ModelParams wants k_vals, dt goes into model.run(dt=...).
    """
    k3 = float(p["k3_scale"])
    k_vals = np.array([1.0, 1.0, k3], dtype=float)
    return ModelParams(
        eps=float(p["eps"]),
        g=float(p["g"]),
        k_vals=k_vals,
    )

def run_triocta(ref, n_steps=2000):
    p = ref["params"]
    params = params_from_ref(p)
    dt = float(p["dt"])
    seed = int(ref["seed"])

    model = TriOctaPhaseLockModel(params)
    state = make_initial_state(seed)
    hist = model.run(state, n_steps=int(n_steps), dt=dt, seed=seed, version="3.7")
    return hist

def checksum(x):
    x = np.asarray(x, dtype=np.float64)
    x = np.nan_to_num(x, nan=0.0, posinf=1e300, neginf=-1e300)
    w = np.linspace(1.0, 2.0, x.size, dtype=np.float64)
    return float(np.sum(x * w))

def assert_close(a, b, name, rtol=1e-6, atol=1e-8):
    a = np.asarray(a, dtype=np.float64)
    b = np.asarray(b, dtype=np.float64)
    if a.shape != b.shape:
        raise AssertionError(f"{name} shape mismatch: {a.shape} vs {b.shape}")
    if not np.allclose(a, b, rtol=rtol, atol=atol, equal_nan=True):
        d = np.nanmax(np.abs(a - b))
        raise AssertionError(f"{name} mismatch: max|Δ|={d}")

def validate_hist_schema(hist: dict, *, n_steps_expected: int | None = None, name: str = "hist") -> None:
    """
    Validate the minimum 'hist' contract used across the project.
    Fails fast on missing keys, wrong shapes, or non-monotone time.

    Note: '_meta' is OPTIONAL unless you decide to enforce it globally in model_core.py.
    """
    PRINT_META = False

    required = ["t", "kappa", "z", "Omega", "phi_index", "_meta"]
    for k in required:
        if k not in hist:
            raise AssertionError(f"{name}: missing key '{k}'")

    # --- _meta (optional) ---
    meta = hist.get("_meta", None)
    if meta is not None and not isinstance(meta, dict):
        raise AssertionError(f"{name}['_meta']: expected dict, got {type(meta)}")

    # --- t ---
    t = np.asarray(hist["t"])
    if t.ndim != 1 or t.size < 2:
        raise AssertionError(f"{name}['t']: expected 1D array length>=2, got shape {t.shape}")
    if not np.all(np.isfinite(t)):
        raise AssertionError(f"{name}['t']: contains non-finite values")
    if not np.all(np.diff(t) > 0):
        raise AssertionError(f"{name}['t']: must be strictly increasing")

    n = int(t.size)
    if n_steps_expected is not None and n != int(n_steps_expected):
        raise AssertionError(f"{name}: expected n_steps={n_steps_expected}, got {n}")

    # --- kappa, z, phi_index ---
    kappa = np.asarray(hist["kappa"])
    z = np.asarray(hist["z"])
    phi = np.asarray(hist["phi_index"])

    for arr, key in [(kappa, "kappa"), (z, "z"), (phi, "phi_index")]:
        if arr.ndim != 1 or arr.size != n:
            raise AssertionError(f"{name}['{key}']: expected 1D array length {n}, got shape {arr.shape}")

    if not np.issubdtype(kappa.dtype, np.number):
        raise AssertionError(f"{name}['kappa']: expected numeric dtype, got {kappa.dtype}")
    if not np.issubdtype(z.dtype, np.number):
        raise AssertionError(f"{name}['z']: expected numeric dtype, got {z.dtype}")

    if not (np.issubdtype(phi.dtype, np.integer) or np.all(np.equal(phi, np.round(phi)))):
        raise AssertionError(f"{name}['phi_index']: expected integer dtype/values, got {phi.dtype}")

    # --- Omega ---
    Om = np.asarray(hist["Omega"])
    if Om.ndim != 2 or Om.shape != (n, 3):
        raise AssertionError(f"{name}['Omega']: expected shape ({n}, 3), got {Om.shape}")

    # Optional Z vectors (validate only if present)
    for zk in ["Z_total", "Z_macro", "Z_chiral"]:
        if zk in hist:
            Z = np.asarray(hist[zk], dtype=float)
            if Z.ndim != 2 or Z.shape != (n, 3):
                raise AssertionError(f"{name}['{zk}']: expected shape ({n}, 3), got {Z.shape}")
    
    if PRINT_META and "_meta" in hist:
        print(f"[tests] meta: {hist['_meta']}")

refs = json.loads(Path(REFS_JSON).read_text(encoding="utf-8"))
print(f"[tests] loaded {len(refs)} golden refs")

# Suppress warnings during tests
warn_counts = Counter()
with warnings.catch_warnings(record=True) as _wlist:
    warnings.simplefilter("always")

    # ---------- A2) sampler consistency: J_eff must match canonical Jeff(Ω) ----------
    ref0 = refs[0]
    hist0 = run_triocta(ref0, n_steps=2000)
    validate_hist_schema(hist0, n_steps_expected=2000, name=f"{ref0['tag']}:hist")
    obs0 = sample_physics_observables(hist0)
    j_obs = np.asarray(obs0.get('J_eff', []), dtype=float)
    j_can = np.asarray(compute_jeff_series(hist0), dtype=float)
    assert_close(j_obs, j_can, name=f"{ref0['tag']}:J_eff_sampler_vs_canonical", rtol=1e-12, atol=1e-12)
    print("[tests] sampler J_eff consistency: OK")


    # ---------- A) determinism spot-check on first 2 refs ----------
    for ref in refs[:2]:
        h1 = run_triocta(ref, n_steps=2000)
        h2 = run_triocta(ref, n_steps=2000)

        validate_hist_schema(h1, n_steps_expected=2000, name=f"{ref['tag']}:hist1")
        validate_hist_schema(h2, n_steps_expected=2000, name=f"{ref['tag']}:hist2")

        v1 = compute_recursive_velocity_geom(h1, z_key="Z_total", w_kappa=0.0)
        v2 = compute_recursive_velocity_geom(h2, z_key="Z_total", w_kappa=0.0)

        if checksum(v1) != checksum(v2):
            raise AssertionError(f"Determinism failed for {ref['tag']} (checksums differ)")

    print("[tests] determinism: OK")

    # ---------- C) v_rec direction equivalence (FIXED: unit-Z + norm-floor masking) ----------

    RTOL_DIR = 5e-7
    ATOL_DIR = 5e-7

    # If ||Z|| is too small, direction is undefined. Treat those steps as NaN/masked.
    NORM_FLOOR = 1e-9

    print("[tests] v_rec direction equivalence (unit-Z, masked near-zero) ...")

    for ref in refs:
        if ref.get("expected_fail", False) or (ref.get("label") == "expected_fail") or bool(ref.get("summary", {}).get("has_nan", 0)):
            continue

        hist = run_triocta(ref, n_steps=ref.get("n_steps", 2000))
        validate_hist_schema(hist, n_steps_expected=int(ref.get("n_steps", 2000)), name=f"{ref['tag']}:hist")

        z_key = "Z_total"
        if z_key not in hist:
            z_key = "Z_vec" if "Z_vec" in hist else z_key
        if z_key not in hist:
            raise AssertionError(f"{ref['tag']}: missing Z key (Z_total/Z_vec)")

        Z = np.asarray(hist[z_key], dtype=float)
        if Z.ndim != 2 or Z.shape[1] != 3 or Z.shape[0] < 2:
            raise AssertionError(f"{ref['tag']}: bad Z shape for {z_key}: {Z.shape}")

        # --- Build unit directions ONLY where norm is safe ---
        n = np.linalg.norm(Z, axis=1)
        good = n > NORM_FLOOR

        # Unit vectors (NaN where undefined)
        U = np.full_like(Z, np.nan, dtype=float)
        U[good] = Z[good] / n[good, None]

        # --- Canonical direction-only angle (computed locally, no eps tricks) ---
        # θ = arccos( û·û_next ) where both are defined
        good_pairs = good[:-1] & good[1:]
        dots = np.full(Z.shape[0] - 1, np.nan, dtype=float)
        if np.any(good_pairs):
            dots[good_pairs] = np.sum(U[1:][good_pairs] * U[:-1][good_pairs], axis=1)
            dots[good_pairs] = np.clip(dots[good_pairs], -1.0, 1.0)
        v_dir = np.arccos(dots)  # NaN where undefined

        # --- Equivalent angle from chord length on unit sphere ---
        dU = np.linalg.norm(U[1:] - U[:-1], axis=1)  # NaN where undefined
        x = np.clip(dU / 2.0, 0.0, 1.0)
        v_from_dU = 2.0 * np.arcsin(x)               # NaN where undefined

        # Compare only where both are finite (defined)
        m = np.isfinite(v_dir) & np.isfinite(v_from_dU)
        if np.sum(m) < 10:
            frac_bad = float(np.mean(~good))
            min_norm = float(np.nanmin(n)) if np.any(np.isfinite(n)) else float("nan")

            # If this is an expected-fail ref OR the Z direction is undefined almost everywhere,
            # skip the equivalence check (direction v_rec is not meaningful here).
            if ref.get("expected_fail", False) or frac_bad > 0.95 or (not np.any(np.isfinite(Z))):
                print(f"[tests] vrec_dir_unitZ SKIP {ref['tag']} "
                      f"(min||Z||={min_norm:.3e}, frac_bad={frac_bad:.3f})")
                continue

            raise AssertionError(
                f"{ref['tag']}: not enough defined points for v_rec direction test "
                f"(min||Z||={min_norm:.3e}, frac(||Z||<=floor)={frac_bad:.3f})"
            )

        a = v_dir[m]
        b = v_from_dU[m]

        if not np.allclose(a, b, rtol=RTOL_DIR, atol=ATOL_DIR):
            diff = float(np.max(np.abs(a - b)))
            raise AssertionError(f"{ref['tag']}:vrec_dir_unitZ mismatch: max|Δ|={diff}")

    print("[tests] v_rec direction equivalence (unit-Z, masked near-zero): OK")


    # ---------- B) golden comparisons ----------
    RTOL = 1e-5
    ATOL = 1e-7

    for ref in refs:
        hist = run_triocta(ref, n_steps=2000)
        validate_hist_schema(hist, n_steps_expected=2000, name=f"{ref['tag']}:hist")
        v = compute_recursive_velocity_geom(hist, z_key="Z_total", w_kappa=0.0)

        data = np.load(ref["npz"])
        v_gold = data["vrec"]

        assert_close(v, v_gold, name=f"{ref['tag']}:vrec", rtol=RTOL, atol=ATOL)

    print("[tests] golden comparisons: OK")
    print("[tests] ALL PASS ✅")

# Summarize warnings
for w in _wlist:
    msg = str(w.message).lower()
    if "overflow" in msg:
        warn_counts["overflow"] += 1
    elif "invalid" in msg:
        warn_counts["invalid"] += 1
    elif "divide" in msg:
        warn_counts["divide"] += 1
    else:
        warn_counts["other"] += 1

print(f"[tests] warnings summary: overflow={warn_counts['overflow']}, "
      f"invalid={warn_counts['invalid']}, divide={warn_counts['divide']}, other={warn_counts['other']}")
