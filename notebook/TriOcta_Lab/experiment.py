"""One TORMENT trajectory. All figures and the optional RSB pass read its history."""
from pathlib import Path
import csv
import json
import sys
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "v40"))
from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from definitions import (compute_jeff_series, vrec_geom_direction, compute_recursive_velocity_geom,
                         analyze_rsb_history, count_sign_flips)
from seed_emission import GapGate, check_emission
from phase_triad_sync import triad_coherence
from rsb_model import RSBParams, RSBModel


def initial(seed, mode="alignment"):
    rng = np.random.default_rng(seed)
    raw = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    if mode == "ui":
        return raw / (np.linalg.norm(raw) + 1e-12)
    raw *= 0.1
    if mode == "alignment":
        raw /= np.linalg.norm(raw)
    return raw


def trajectory(p):
    k = default_k_triplet(p["k_mode"], p["k_alpha"])
    k[2] *= p["k3_scale"]
    params = ModelParams(k_vals=k, **{k:p[k] for k in (
        "eps","g","lambda_phase","lambda_vp","gamma","theta_lock","z_alpha","z_beta",
        "omega_noise_sigma","phi_step_per_iter","d24_steps")})
    if p["omega_noise_sigma"] > 0:
        np.random.seed(p["seed"] % (2**32))
    state = ModelState(initial(p["seed"], p["initial"]))
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
        h = TriOctaPhaseLockModel(params).run(state, n_steps=p["steps"], dt=p["dt"],
                                               seed=p["seed"], version="TORMENT / TriOcta Lab 1")
    return h


def numeric(a):
    a = np.asarray(a)
    if np.isfinite(a).all():
        return a.tolist()
    return np.where(np.isfinite(a), a, None).tolist()


def save_csv(name, columns):
    with open(name, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(columns)
        w.writerows(zip(*columns.values(), strict=True))


def spectrum(p, jeff):
    from toy_3d_triocta import tri_to_rsb_params
    used=None
    if p["rsb_link"]:
        # Cubic chirality may overflow before the alignment observables do.
        # Only the downstream map uses the contiguous finite prefix of J.
        bad=np.flatnonzero(~np.isfinite(jeff))
        used=int(bad[0]) if len(bad) else len(jeff)
        print(f"RSB link uses {used} / {len(jeff)} J samples", flush=True)
        if used==0:
            raise ValueError("No finite J samples for the linked RSB input")
        a, mu, gamma = tri_to_rsb_params({"J_eff": jeff[:used]}, p["alpha"])
    else:
        a, mu, gamma = p["alpha"], p["mu"], p["rsb_gamma"]
    if not np.isfinite([a,mu,gamma]).all():
        raise ValueError("Non-finite RSB parameters")
    rp = RSBParams(alpha=a, mu=mu, gamma=gamma, kappa_L=p["kappa_L"],
                   kappa_S=p["kappa_S"], eta=p["eta"], adaptive_alpha=p["adaptive_alpha"])
    psi = RSBModel(rp).run(n_steps=p["rsb_steps"], seed=p["rsb_seed"])
    if not np.isfinite(psi).all():
        np.savez_compressed("rsb_nonfinite.npz",psi=psi)
        raise ValueError("RSB reached a non-finite value. Raw ψ saved.")
    stats = analyze_rsb_history(psi, verbose=False, seed=p["rsb_seed"])
    energy = stats["E_t_m"]
    series = dict(entropy=stats["spectral_entropy_series"], band=stats["dom_band_series"],
                  drift=stats["d_series"], variance=stats["sigma_spec_series"], h=stats["h_series"])
    n = len(energy)
    save_csv("spectrum.csv", {**{k:np.pad(v.astype(float),(0,n-len(v)),constant_values=np.nan)
                                  for k,v in series.items()}, **{f"E{i}":e for i,e in enumerate(energy.T)}})
    np.savez_compressed("rsb.npz", psi=psi, energy=energy, **series)
    return dict(label=stats["meta_label"], j_samples=used, alpha=float(a), mu=float(mu), gamma=float(gamma),
                energy=numeric(energy), entropy=numeric(series["entropy"]), band=numeric(series["band"]))


def observe(p, h):
    from diagnose_bottom_lid import summarize_run
    from run_patch39_unified import detect_slip
    summary = summarize_run(h)
    n = summary["finite_last_step"] + 1
    if n <= 0:
        raise ValueError("No finite samples in this run.")
    # This is the pre-step history, including the initial row. Do not emit on row 0.
    hist = {k:v[:n] for k,v in h.items() if k != "_meta"}
    omega = hist["Omega"]
    jeff = compute_jeff_series(hist)
    gates = [GapGate(n_sectors=p["n_sectors"], gap_center_deg=p[f"gap_center{i}"],
                     gap_width_deg=p["gap_width_deg"], require_coherence=p["require_coherence"],
                     coherence_min=p["coherence_min"], mode=p["emission_mode"]) for i in range(3)]
    phase = np.empty(n)
    coherence = np.empty(n)
    mask = np.zeros(n, dtype=int)
    slip = np.zeros(n, dtype=int)
    for i in range(n):
        coherence[i], phase[i], _ = triad_coherence(omega[i])
        if i == 0:
            continue
        state = ModelState(omega[i], phi_index=int(hist["phi_index"][i]))
        for c, gate in enumerate(gates):
            if c in check_emission(state, gate)["channels"]:
                mask[i] |= 1 << c
        if i > 1:
            slip[i] = detect_slip(phase[i-1], phase[i], p["slip_tol"]) or 0
    ray = np.abs((np.degrees(phase) + 30) % 60 - 30)
    delta = hist["dot_vec_macro"] - hist["dot_vec_chiral"]
    fields = {key:hist[key] for key in ("t","kappa","z","phi_index","cycle_stage","identity_state",
                                         "dot_vec_macro","dot_vec_chiral","dot_chiral_macro")}
    fields.update(delta=delta, J_eff=jeff, coherence=coherence, phase=phase, emission=mask,
                  ray_deg=ray, slip=slip, turn=np.r_[np.nan, vrec_geom_direction(hist,p["z_key"])],
                  v_rec=np.r_[np.nan,compute_recursive_velocity_geom(hist,z_key=p["z_key"],
                                                              w_kappa=p["w_kappa"])])
    rng = np.random.default_rng(p["seed"])
    for key in ("J_eff", "z", "kappa"):
        fields[key+"_obs"] = fields[key] + rng.normal(0, p["noise_sigma"], n)
    for i in range(3):
        fields[f"mag{i}"] = np.abs(omega[:,i])
        fields[f"arg{i}"] = np.angle(omega[:,i])
        for key in ("Z_vec","Z_macro","Z_chiral","uxy_coords"):
            fields[key+str(i)] = hist[key][:,i]
    save_csv("trace.csv", fields)
    event = mask != 0
    save_csv("events.csv", {k:fields[k][event] for k in ("t","emission","phase","ray_deg","J_eff","coherence")})
    summary.update(finite_samples=n, events=int(event.sum()), sync3=int((mask==7).sum()),
                   slips=int((slip!=0).sum()), sign_flips=int(count_sign_flips(jeff)))
    return fields, summary


def run(p):
    print("TORMENT · recording shared Ω", flush=True)
    h = trajectory(p)
    np.savez_compressed("history.npz", **{k:v for k,v in h.items() if k!="_meta"})
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
        fields, summary = observe(p,h)
    save_csv("summary.csv", {k:[v] for k,v in {**p, **summary}.items()})
    print("Finite samples:", summary["finite_samples"], "/", p["steps"], flush=True)
    data = dict(params=p, meta=h["_meta"], summary={k:numeric(v) for k,v in summary.items()},
                series={k:numeric(a) for k,a in fields.items()})
    if p["rsb"]:
        print("Evaluating downstream RSB", flush=True)
        try:
            data["rsb"] = spectrum(p,fields["J_eff"])
        except (ValueError,FloatingPointError,OverflowError) as exc:
            data["rsb_error"]=str(exc)
            print("RSB unavailable:",exc,flush=True)
    Path("result.json").write_text(json.dumps(data, allow_nan=False, separators=(",",":")),encoding="utf-8")
