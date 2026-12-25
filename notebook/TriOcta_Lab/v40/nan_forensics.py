# nan_forensics.py
# ------------------------------------------------------------
# External NaN forensics (no model edits, no scan edits)
# ------------------------------------------------------------

import json
import numpy as np
from pathlib import Path
from typing import Dict, Any


def first_nonfinite_index(arr: np.ndarray):
    if arr is None:
        return None
    mask = ~np.isfinite(arr)
    idx = np.where(mask)[0]
    return int(idx[0]) if len(idx) else None


def analyze_history(history: Dict[str, np.ndarray], window: int = 2) -> Dict[str, Any]:
    """
    Post-mortem analysis of a model history.
    Finds the first non-finite event and extracts local context.
    """
    report = {
        "status": "ok",
        "first_failure": None,
        "quantities": {},
        "context": {},
    }

    # Check each numeric history
    first_events = {}
    for key, arr in history.items():
        if not isinstance(arr, np.ndarray):
            continue
        idx = first_nonfinite_index(arr)
        if idx is not None:
            first_events[key] = idx

    if not first_events:
        return report

    # Determine earliest failure
    fail_key = min(first_events, key=lambda k: first_events[k])
    fail_t = first_events[fail_key]

    report["status"] = "nan"
    report["first_failure"] = {
        "quantity": fail_key,
        "t": fail_t,
    }
    report["quantities"] = first_events

    # Extract context window
    for key, arr in history.items():
        if not isinstance(arr, np.ndarray):
            continue
        t0 = max(0, fail_t - window)
        t1 = min(len(arr), fail_t + window + 1)
        report["context"][key] = arr[t0:t1].tolist()

    return report


def run_forensics(
    run_fn,
    params,
    seed: int,
    n_steps: int,
    dt: float,
    out_dir: str,
):
    """
    run_fn(params, seed, n_steps, dt) -> history dict
    """
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    try:
        history = run_fn(params, seed, n_steps, dt)
        exc = None
    except Exception as e:
        # If your runner already preserves partial history, plug it here
        history = getattr(e, "history", {})
        exc = repr(e)

    report = analyze_history(history)
    report["seed"] = int(seed)
    report["exception"] = exc

    out_file = out_dir / f"nan_seed_{seed}.json"
    out_file.write_text(json.dumps(report, indent=2))

    return report
