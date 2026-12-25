# run_unified_diagnostics.py
from __future__ import annotations

import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

from model_core import ModelParams, ModelState, TriOctaPhaseLockModel
from constants_selector import default_k_triplet
from definitions import compute_jeff_from_omega
from latent_foreclosure import compute_option_volume

# NOTE: triad sync is already applied inside model_core.phase_lock_step() when params.lambda_phase > 0.
from phase_triad_sync import triad_coherence
from seed_emission import GapGate, check_emission, make_payload
from trajectory_logging import write_trajectory_log

# Optional external entity world (decoupled)
try:
    from seed_entities import SeedWorld
except Exception:
    SeedWorld = None  # type: ignore


def _wrap_angle_pi(a: float) -> float:
    return (a + math.pi) % (2.0 * math.pi) - math.pi


def detect_slip(phi_prev: float, phi_now: float, slip_tol: float = 0.25) -> Optional[int]:
    """
    Detect a triadic slip: ΔΦ ≈ ±2π/3.
    Returns +1 for +2π/3, -1 for -2π/3, None otherwise.
    """
    d = _wrap_angle_pi(phi_now - phi_prev)
    target = 2.0 * math.pi / 3.0
    if abs(d - target) <= slip_tol:
        return +1
    if abs(d + target) <= slip_tol:
        return -1
    return None


def is_finite_state(state: ModelState) -> bool:
    try:
        Om = np.asarray(state.Omega, dtype=np.complex128).reshape(3)
        if not np.all(np.isfinite(Om.real)) or not np.all(np.isfinite(Om.imag)):
            return False
        return True
    except Exception:
        return False


def _init_omega0(seed: int, scale: float = 0.1) -> np.ndarray:
    rng = np.random.default_rng(seed)
    return scale * (rng.standard_normal(3) + 1j * rng.standard_normal(3))


@dataclass
class RunCfg:
    seed: int
    gap_center0: float
    gap_center1: float
    gap_center2: float
    eps: float
    g: float
    dt: float
    steps: int
    k_mode: str
    k_alpha: float
    lambda_phase: float

    lf_alpha: float
    lf_persist: int

    # latent foreclosure (LF) probe
    lf_enable: bool
    lf_stride: int
    lf_delta: float
    lf_K: int
    lf_N: int
    lf_eps_corridor: float
    lf_eta: float
    lf_s_thresh: float
    lf_warmup: int

    # emission trigger config
    n_sectors: int
    gap_center_deg: float
    gap_width_deg: float
    require_coherence: bool
    coherence_min: float
    emission_mode: str  # "partial" or "coherent"

    # slip config
    slip_tol: float
    jeff_zero: float

    # logging
    log_stride: int

    # optional external seeds
    spawn_external: bool
    seed_speed: float
    seed_drag: float
    seed_trail_len: int


def run_one(cfg: RunCfg, outdir: Path) -> None:
    outdir.mkdir(parents=True, exist_ok=True)

    # ---- outputs
    perstep_csv = outdir / f"perstep_seed{cfg.seed}.csv"
    events_csv = outdir / f"events_seed{cfg.seed}.csv"
    summary_csv = outdir / "summary.csv"

    # ---- model init
    k_vals = default_k_triplet(mode=cfg.k_mode, alpha=cfg.k_alpha)
    params = ModelParams(eps=cfg.eps, g=cfg.g, k_vals=k_vals)
    # IMPORTANT: enable triad sync only via params; do NOT re-apply in this runner.
    params.lambda_phase = float(cfg.lambda_phase)

    model = TriOctaPhaseLockModel(params)
    state = ModelState(Omega=_init_omega0(cfg.seed, scale=0.1).copy())

    # ---- trigger gate
    gates = [
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center0, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center1, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
        GapGate(n_sectors=cfg.n_sectors, gap_center_deg=cfg.gap_center2, gap_width_deg=cfg.gap_width_deg,
                require_coherence=cfg.require_coherence, coherence_min=cfg.coherence_min, mode=cfg.emission_mode),
    ]

    # ---- optional external seed world
    world = None
    if cfg.spawn_external:
        if SeedWorld is None:
            raise RuntimeError("seed_entities.py not importable, but --spawn_external was set.")
        world = SeedWorld(dt=1.0, drag=cfg.seed_drag, trail_len=cfg.seed_trail_len)

    lf_R0: Optional[float] = None
    lf_tau_rel: Optional[int] = None
    lf_below_rel_count = 0

    # ---- LF trackers (summary)
    lf_min_V: Optional[float] = None
    lf_min_R: Optional[float] = None
    lf_min_surv: Optional[float] = None
    lf_tau: Optional[int] = None
    lf_persist = 2
    lf_below_count = 0

    lf_tau_prune: Optional[int] = None
    lf_below_prune_count = 0

    # ---- other trackers
    phi_prev: Optional[float] = None
    slip_count = 0
    slip_plus = 0
    slip_minus = 0
    slips_near_jeff0 = 0

    emit_events_total = 0
    emit_sync3 = 0
    emit_partial = 0
    emit_none = 0
    emitted_channels_counts = {0: 0, 1: 0, 2: 0}

    finite_last_step = -1

    # ---- CSV writers
    perstep_fields = [
        "seed","step","phi_index",
        "finite",
        "lf_V_opt","lf_R_opt","lf_survival_frac",
        "S_mag","Phi_coll",
        "J_eff","kappa",
        "Omega0_re","Omega0_im","Omega1_re","Omega1_im","Omega2_re","Omega2_im",
        "slip","slip_near_jeff0",
        "emit","emit_n","emit_channels",
    ]
    events_fields = [
        "seed","step","phi_index",
        "event_type",  # "slip" or "emit"
        "channel",     # for emission events; blank for slip
        "S_mag","Phi_coll","J_eff","kappa",
    ]

    def open_writer(path: Path, fields: List[str]) -> Tuple[csv.DictWriter, Any]:
        f = path.open("w", newline="", encoding="utf-8")
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        return w, f

    w_step, f_step = open_writer(perstep_csv, perstep_fields)
    w_evt, f_evt = open_writer(events_csv, events_fields)

    try:
        for _ in range(int(cfg.steps)):
            # ---- core dynamics
            model.step(state, dt=cfg.dt)

            # model_core uses state.step; keep it canonical
            step_i = int(getattr(state, "step", 0))
            phi_index = int(getattr(state, "phi_index", -1))

            finite = is_finite_state(state)
            if finite:
                finite_last_step = step_i

            Om = np.asarray(state.Omega, dtype=np.complex128).reshape(3)
            kappa = float(np.linalg.norm(Om))
            J = float(compute_jeff_from_omega(Om))

            # ---- coherence
            S_mag, Phi_coll, _ = triad_coherence(Om)

            # ---- latent foreclosure (stride-gated)
            lf_V_opt: Any = ""
            lf_R_opt: Any = ""
            lf_surv: Any = ""

            if cfg.lf_enable and (cfg.lf_stride > 0) and (step_i % cfg.lf_stride == 0) and (step_i >= cfg.lf_warmup) and finite:
                lf = compute_option_volume(
                    model,
                    state,
                    delta=cfg.lf_delta,
                    K=cfg.lf_K,
                    N=cfg.lf_N,
                    eps_corridor=cfg.lf_eps_corridor,
                    eps_norm=1.0,
                )
                v = float(lf["V_opt"])
                r = float(lf["R_opt"])
                sf = float(lf["survival_frac"])

                lf_V_opt = v
                lf_R_opt = r
                lf_surv = sf

                v_ok = np.isfinite(v)
                r_ok = np.isfinite(r)

                # summary trackers
                if v_ok:
                    lf_min_V = v if (lf_min_V is None or v < lf_min_V) else lf_min_V

                if r_ok:
                    lf_min_R = r if (lf_min_R is None or r < lf_min_R) else lf_min_R

                lf_min_surv = sf if (lf_min_surv is None or sf < lf_min_surv) else lf_min_surv
                    
                # establish baseline (first valid LF evaluation)
                if lf_R0 is None and np.isfinite(r) and r > 0.0:
                    lf_R0 = r

                # relative-foreclosure persistence: R_opt <= alpha * R0 for P consecutive checks
                if lf_R0 is not None:
                    if r <= cfg.lf_alpha * lf_R0:
                        lf_below_rel_count += 1
                    else:
                        lf_below_rel_count = 0

                    if lf_tau_rel is None and lf_below_rel_count >= cfg.lf_persist:
                        lf_tau_rel = step_i

                # --- pruning clock (probe extinction): survival_frac <= s_thresh for P consecutive checks
                if sf <= cfg.lf_s_thresh:
                    lf_below_prune_count += 1
                else:
                    lf_below_prune_count = 0

                if lf_tau_prune is None and lf_below_prune_count >= cfg.lf_persist:
                    lf_tau_prune = step_i

            # ---- slip detection
            slip = None
            slip_near_jeff0 = False
            if finite and phi_prev is not None:
                s = detect_slip(phi_prev, Phi_coll, slip_tol=cfg.slip_tol)
                if s is not None:
                    slip = int(s)
                    slip_count += 1
                    if slip == +1:
                        slip_plus += 1
                    else:
                        slip_minus += 1
                    slip_near_jeff0 = abs(J) <= cfg.jeff_zero
                    if slip_near_jeff0:
                        slips_near_jeff0 += 1

                    w_evt.writerow({
                        "seed": cfg.seed, "step": step_i, "phi_index": phi_index,
                        "event_type": "slip", "channel": "",
                        "S_mag": S_mag, "Phi_coll": Phi_coll, "J_eff": J, "kappa": kappa
                    })

            if finite:
                phi_prev = Phi_coll

            # ---- emission trigger (per-channel gates; allows none/1/2/3)
            channels: List[int] = []
            dec_ref: Optional[Dict[str, Any]] = None

            for ch in (0, 1, 2):
                dec_ch = check_emission(state, gates[ch])
                if dec_ref is None:
                    dec_ref = dec_ch
                if ch in dec_ch["channels"]:
                    channels.append(ch)

            emit = len(channels) > 0

            if not emit:
                emit_none += 1
            else:
                emit_events_total += 1
                if len(channels) == 3:
                    emit_sync3 += 1
                else:
                    emit_partial += 1

                for ch in channels:
                    emitted_channels_counts[int(ch)] += 1

                    # optional: external entity spawn (still decoupled)
                    if world is not None:
                        payload = make_payload(state, int(ch), extra={
                            "S_mag": float(S_mag),
                            "Phi_coll": float(Phi_coll),
                            "J_eff": float(J),
                        })

                        ch_i = int(ch)
                        axis = np.zeros(3, dtype=float)
                        axis[ch_i] = 1.0

                        theta = float(Phi_coll)
                        if ch_i == 0:
                            perp = np.array([0.0, np.cos(theta), np.sin(theta)], dtype=float)
                        elif ch_i == 1:
                            perp = np.array([np.cos(theta), 0.0, np.sin(theta)], dtype=float)
                        else:
                            perp = np.array([np.cos(theta), np.sin(theta), 0.0], dtype=float)

                        eps_lane = 0.10
                        vdir = axis + eps_lane * perp
                        n = float(np.linalg.norm(vdir))
                        if n > 0.0:
                            vdir = vdir / n

                        vel = cfg.seed_speed * vdir

                        world.spawn(
                            born_step=step_i,
                            channel=ch_i,
                            pos=np.zeros(3, dtype=float),
                            vel=vel,
                            payload=payload,
                        )

                    w_evt.writerow({
                        "seed": cfg.seed, "step": step_i, "phi_index": phi_index,
                        "event_type": "emit", "channel": int(ch),
                        "S_mag": float(S_mag), "Phi_coll": float(Phi_coll),
                        "J_eff": float(J), "kappa": float(kappa)
                    })

            if world is not None:
                world.step()

            # ---- per-step logging
            if cfg.log_stride > 0 and (step_i % cfg.log_stride == 0):
                w_step.writerow({
                    "seed": cfg.seed,
                    "step": step_i,
                    "phi_index": phi_index,
                    "finite": finite,
                    "lf_V_opt": lf_V_opt,"lf_R_opt": lf_R_opt,
                    "lf_survival_frac": lf_surv,
                    "S_mag": S_mag,
                    "Phi_coll": Phi_coll,
                    "J_eff": J,
                    "kappa": kappa,
                    "Omega0_re": float(Om[0].real), "Omega0_im": float(Om[0].imag),
                    "Omega1_re": float(Om[1].real), "Omega1_im": float(Om[1].imag),
                    "Omega2_re": float(Om[2].real), "Omega2_im": float(Om[2].imag),
                    "slip": "" if slip is None else slip,
                    "slip_near_jeff0": "" if slip is None else slip_near_jeff0,
                    "emit": emit,
                    "emit_n": len(channels),
                    "emit_channels": ",".join(str(c) for c in channels),
                })

    finally:
        f_step.close()
        f_evt.close()

    # ---- append run summary row
    summary_fields = [
        "seed","eps","g","dt","steps","k_mode","k_alpha","lambda_phase",
        # LF config + results
        "lf_alpha","lf_persist","lf_R0","lf_tau_rel",
        "lf_enable","lf_stride","lf_delta","lf_K","lf_N","lf_eps_corridor","lf_eta",
        "lf_tau","lf_min_V_opt","lf_min_survival_frac","lf_s_thresh","lf_warmup","lf_tau_prune",
        # other run summaries
        "finite_last_step","lf_min_R_opt",
        "slip_count","slip_plus","slip_minus","slips_near_jeff0",
        "emit_events_total","emit_sync3","emit_partial","emit_none",
        "emit_ch0","emit_ch1","emit_ch2",
        "gap_center_deg","gap_width_deg","require_coherence","coherence_min","emission_mode",
        "slip_tol","jeff_zero",
        "log_stride",
    ]

    row = {
        "seed": cfg.seed, "eps": cfg.eps, "g": cfg.g, "dt": cfg.dt, "steps": cfg.steps,
        "k_mode": cfg.k_mode, "k_alpha": cfg.k_alpha, "lambda_phase": cfg.lambda_phase,

        "lf_alpha": cfg.lf_alpha,
        "lf_persist": cfg.lf_persist,
        "lf_R0": "" if lf_R0 is None else lf_R0,
        "lf_tau_rel": "" if lf_tau_rel is None else lf_tau_rel,

        "lf_enable": cfg.lf_enable,
        "lf_stride": cfg.lf_stride,
        "lf_delta": cfg.lf_delta,
        "lf_K": cfg.lf_K,
        "lf_N": cfg.lf_N,
        "lf_eps_corridor": cfg.lf_eps_corridor,
        "lf_eta": cfg.lf_eta,
        "lf_tau": "" if lf_tau is None else lf_tau,
        "lf_min_V_opt": "" if lf_min_V is None else lf_min_V,
        "lf_min_survival_frac": "" if lf_min_surv is None else lf_min_surv,

        "lf_s_thresh": cfg.lf_s_thresh,
        "lf_warmup": cfg.lf_warmup,
        "lf_tau_prune": "" if lf_tau_prune is None else lf_tau_prune,

        "finite_last_step": finite_last_step,"lf_min_R_opt": "" if lf_min_R is None else lf_min_R,
        "slip_count": slip_count, "slip_plus": slip_plus, "slip_minus": slip_minus,
        "slips_near_jeff0": slips_near_jeff0,
        "emit_events_total": emit_events_total, "emit_sync3": emit_sync3,
        "emit_partial": emit_partial, "emit_none": emit_none,
        "emit_ch0": emitted_channels_counts[0],
        "emit_ch1": emitted_channels_counts[1],
        "emit_ch2": emitted_channels_counts[2],
        "gap_center_deg": cfg.gap_center_deg, "gap_width_deg": cfg.gap_width_deg,
        "require_coherence": cfg.require_coherence, "coherence_min": cfg.coherence_min,
        "emission_mode": cfg.emission_mode,
        "slip_tol": cfg.slip_tol, "jeff_zero": cfg.jeff_zero,
        "log_stride": cfg.log_stride,
    }

    write_header = not summary_csv.exists()
    with summary_csv.open("a", newline="", encoding="utf-8") as f_sum:
        w = csv.DictWriter(f_sum, fieldnames=summary_fields)
        if write_header:
            w.writeheader()
        w.writerow(row)

        # ---- trajectory classification logging (one row per spawned external entity)
        if world is not None:
            meta = {
                "seed": cfg.seed,
                "lambda_phase": cfg.lambda_phase,
                "eps": cfg.eps,
                "g": cfg.g,
                "dt": cfg.dt,
                "steps": cfg.steps,
            }
            write_trajectory_log(
                world,
                out_path=str(outdir / f"seed_trajectories_seed{cfg.seed}.csv"),
                run_meta=meta,
            )

    print(f"[OK] seed={cfg.seed} -> {outdir}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", type=str, default="outputs_patch39_unified")

    ap.add_argument("--seed_lo", type=int, default=0)
    ap.add_argument("--seed_hi", type=int, default=3)

    ap.add_argument("--gap_center0", type=float, default=0.0)
    ap.add_argument("--gap_center1", type=float, default=7.0)
    ap.add_argument("--gap_center2", type=float, default=-7.0)

    ap.add_argument("--eps", type=float, default=0.05)
    ap.add_argument("--g", type=float, default=0.20)
    ap.add_argument("--dt", type=float, default=0.05)
    ap.add_argument("--steps", type=int, default=20000)

    ap.add_argument("--k_mode", type=str, default="theta_soft")
    ap.add_argument("--k_alpha", type=float, default=1.0)

    ap.add_argument("--lambda_phase", type=float, default=0.0)

    ap.add_argument("--lf_alpha", type=float, default=0.1)      # relative drop fraction
    ap.add_argument("--lf_persist", type=int, default=2)        # required consecutive hits

    # LF args
    ap.add_argument("--lf_enable", action="store_true")
    ap.add_argument("--lf_stride", type=int, default=50)
    ap.add_argument("--lf_delta", type=float, default=1e-4)
    ap.add_argument("--lf_K", type=int, default=5)
    ap.add_argument("--lf_N", type=int, default=24)
    ap.add_argument("--lf_eps_corridor", type=float, default=0.05)
    ap.add_argument("--lf_eta", type=float, default=1e-8)
    ap.add_argument("--lf_s_thresh", type=float, default=0.2)
    ap.add_argument("--lf_warmup", type=int, default=200)

    # emission trigger
    ap.add_argument("--n_sectors", type=int, default=24)
    ap.add_argument("--gap_center_deg", type=float, default=0.0)
    ap.add_argument("--gap_width_deg", type=float, default=5.0)
    ap.add_argument("--require_coherence", action="store_true")
    ap.add_argument("--coherence_min", type=float, default=0.65)
    ap.add_argument("--emission_mode", type=str, default="partial", choices=["partial", "coherent"])

    # slips
    ap.add_argument("--slip_tol", type=float, default=0.25)
    ap.add_argument("--jeff_zero", type=float, default=1e-6)

    # logging
    ap.add_argument("--log_stride", type=int, default=10)

    # external entities
    ap.add_argument("--spawn_external", action="store_true")
    ap.add_argument("--seed_speed", type=float, default=1.0)
    ap.add_argument("--seed_drag", type=float, default=0.02)
    ap.add_argument("--seed_trail_len", type=int, default=200)

    args = ap.parse_args()
    outdir = Path(args.outdir)

    for seed in range(args.seed_lo, args.seed_hi + 1):
        cfg = RunCfg(
            seed=seed,
            gap_center0=args.gap_center0,
            gap_center1=args.gap_center1,
            gap_center2=args.gap_center2,
            eps=args.eps, g=args.g, dt=args.dt, steps=args.steps,
            k_mode=args.k_mode, k_alpha=args.k_alpha,
            lambda_phase=args.lambda_phase,

            lf_alpha=args.lf_alpha,
            lf_persist=args.lf_persist,
            lf_enable=bool(args.lf_enable),
            lf_stride=args.lf_stride,
            lf_delta=args.lf_delta,
            lf_K=args.lf_K,
            lf_N=args.lf_N,
            lf_eps_corridor=args.lf_eps_corridor,
            lf_eta=args.lf_eta,
            lf_s_thresh=args.lf_s_thresh,
            lf_warmup=args.lf_warmup,

            n_sectors=args.n_sectors,
            gap_center_deg=args.gap_center_deg,
            gap_width_deg=args.gap_width_deg,
            require_coherence=bool(args.require_coherence),
            coherence_min=args.coherence_min,
            emission_mode=args.emission_mode,

            slip_tol=args.slip_tol,
            jeff_zero=args.jeff_zero,

            log_stride=args.log_stride,

            spawn_external=bool(args.spawn_external),
            seed_speed=args.seed_speed,
            seed_drag=args.seed_drag,
            seed_trail_len=args.seed_trail_len,
        )
        run_one(cfg, outdir)


if __name__ == "__main__":
    main()
