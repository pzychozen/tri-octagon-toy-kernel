from __future__ import annotations
import csv
import os
import numpy as np
from seed_trajectory_analysis import classify_trajectory


def wrap_pi(a: float) -> float:
    """Wrap angle to (-pi, pi]."""
    return float((a + np.pi) % (2 * np.pi) - np.pi)


def ang_diff(a: float, b: float) -> float:
    """Wrapped difference a-b in (-pi, pi]."""
    return wrap_pi(a - b)


def nearest_ray_distance(theta: float, n_rays: int = 6) -> float:
    """
    Distance (radians) from theta to nearest ray among n_rays evenly spaced.
    For n_rays=6, rays at k*60 degrees.
    """
    t = (theta + 2 * np.pi) % (2 * np.pi)
    step = 2 * np.pi / n_rays
    k = int(round(t / step)) % n_rays
    ray = k * step
    d = abs(ang_diff(t, ray))
    return float(d)


def sector_index(theta: float, n: int = 6) -> int:
    """0..n-1 by dividing circle into n equal sectors."""
    t = (theta + 2 * np.pi) % (2 * np.pi)
    return int(np.floor(t / (2 * np.pi / n))) % n


def _as_vec3(x, default=(np.nan, np.nan, np.nan)) -> np.ndarray:
    try:
        v = np.asarray(x, dtype=float).reshape(-1)
    except Exception:
        v = np.asarray(default, dtype=float)
    if v.size < 3:
        out = np.asarray(default, dtype=float)
        out[: v.size] = v
        return out
    return v[:3]


def write_trajectory_log(world, out_path: str, run_meta: dict | None = None) -> None:
    """
    Writes one row per spawned seed entity with a geometry-only classification.

    IMPORTANT RULE:
      - This logger MUST NOT mutate entity state.
      - In particular, DO NOT set e.vel0 here.

    Assumes world.entities items have:
      - eid, born_step, channel, r_history, z_history, pos, vel
      - optionally: vel0 (true initial velocity stored at spawn), x_history, y_history
    """
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    run_meta = run_meta or {}

    fieldnames = [
        # run meta (safe, repeat per row)
        "seed", "lambda_phase", "eps", "g", "dt", "steps",
        # entity identity
        "entity_id", "born_step", "channel",
        # classification
        "traj_class", "n_samples",
        # geometry summaries
        "r0", "r_end", "r_max", "r_min",
        "z0", "z_end", "z_max", "z_min",
        "r_slope_mean", "r_slope_min", "r_slope_max",
        # XY angular diagnostics (hexagram/prism)
        "theta0", "theta_end", "theta_drift",
        "theta_min", "theta_max", "theta_range", "theta_unwrapped_span",
        "sector6", "tri_parity",
        "dist_to_ray_deg",
        # corridor alignment
        "rho_end", "corridor_angle",
        # final state
        "x_end", "y_end", "z_end_pos",
        # initial velocity (direction)
        "vx0", "vy0", "vz0",
    ]

    with open(out_path, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()

        for e in getattr(world, "entities", []):
            r_hist = getattr(e, "r_history", None)
            z_hist = getattr(e, "z_history", None)
            if not r_hist or not z_hist:
                continue

            r = np.asarray(r_hist, dtype=float)
            z = np.asarray(z_hist, dtype=float)
            if r.size < 1 or z.size < 1:
                continue

            cls = classify_trajectory(r)
            dr = np.diff(r) if r.size >= 2 else np.array([0.0], dtype=float)

            # end position
            pos = _as_vec3(getattr(e, "pos", None))
            x_end, y_end, z_endpos = float(pos[0]), float(pos[1]), float(pos[2])

            # vel0 MUST be stored at spawn time (best). If absent, we fall back to current vel.
            vel0 = _as_vec3(getattr(e, "vel0", getattr(e, "vel", None)))
            vx0, vy0, vz0 = float(vel0[0]), float(vel0[1]), float(vel0[2])

            # angles (channel-aware plane)
            ch = int(getattr(e, "channel", 0))

            # end plane-coordinates
            if ch == 0:
                # axis X -> use YZ plane
                a_end, b_end = y_end, z_endpos
                a0, b0 = vy0, vz0
            elif ch == 1:
                # axis Y -> use XZ plane
                a_end, b_end = x_end, z_endpos
                a0, b0 = vx0, vz0
            else:
                # axis Z -> use XY plane
                a_end, b_end = x_end, y_end
                a0, b0 = vx0, vy0

            theta_end = float(np.arctan2(b_end, a_end))
            if (abs(a0) + abs(b0)) > 0:
                theta0 = float(np.arctan2(b0, a0))
            else:
                theta0 = 0.0

            theta_drift = ang_diff(theta_end, theta0)

            # weak fallback theta range
            theta_min = min(theta0, theta_end)
            theta_max = max(theta0, theta_end)
            theta_range = abs(ang_diff(theta_max, theta_min))
            theta_unwrapped_span = 0.0

            sec6 = sector_index(theta_end, 6)
            tri_parity = sec6 % 2 
            dist_ray = nearest_ray_distance(theta_end, 6) 
            dist_ray_deg = float(dist_ray * 180.0 / np.pi)

            # strong theta stats if history exists (use matching plane histories)
            xh = getattr(e, "x_history", None)
            yh = getattr(e, "y_history", None)
            zh = getattr(e, "z_history", None)

            if xh and yh and zh and len(xh) == len(yh) == len(zh) and len(xh) >= 3:
                X = np.asarray(xh, dtype=float)
                Y = np.asarray(yh, dtype=float)
                Z = np.asarray(zh, dtype=float)

                if ch == 0:
                    A, B = Y, Z      # YZ
                elif ch == 1:
                    A, B = X, Z      # XZ
                else:
                    A, B = X, Y      # XY

                th = np.arctan2(B, A)
                th_u = np.unwrap(th)
                theta_min = float(th.min())
                theta_max = float(th.max())
                theta_range = float(theta_max - theta_min)
                theta_unwrapped_span = float(th_u.max() - th_u.min())


            rho_end = float(np.sqrt(x_end * x_end + y_end * y_end))
            corridor_angle = float(np.arctan2(rho_end, abs(z_endpos) + 1e-12))

            row = dict(run_meta)
            row.update({
                "entity_id": getattr(e, "eid", ""),
                "born_step": getattr(e, "born_step", ""),
                "channel": getattr(e, "channel", ""),
                "traj_class": cls,
                "n_samples": int(r.size),

                "r0": float(r[0]),
                "r_end": float(r[-1]),
                "r_max": float(r.max()),
                "r_min": float(r.min()),

                "z0": float(z[0]),
                "z_end": float(z[-1]),
                "z_max": float(z.max()),
                "z_min": float(z.min()),

                "r_slope_mean": float(dr.mean()) if dr.size else 0.0,
                "r_slope_min": float(dr.min()) if dr.size else 0.0,
                "r_slope_max": float(dr.max()) if dr.size else 0.0,

                "theta0": theta0,
                "theta_end": theta_end,
                "theta_drift": theta_drift,
                "theta_min": theta_min,
                "theta_max": theta_max,
                "theta_range": theta_range,
                "theta_unwrapped_span": theta_unwrapped_span,
                "sector6": sec6,
                "tri_parity": tri_parity,
                "dist_to_ray_deg": dist_ray_deg,

                "rho_end": rho_end,
                "corridor_angle": corridor_angle,

                "x_end": x_end,
                "y_end": y_end,
                "z_end_pos": z_endpos,

                "vx0": vx0,
                "vy0": vy0,
                "vz0": vz0,
            })

            w.writerow(row)
