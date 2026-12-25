# classify_nan_logs_v3.py
# ------------------------------------------------------------
# Structural classification of NaN failure modes
# ------------------------------------------------------------

import json
from pathlib import Path
from collections import Counter, defaultdict


def classify(report):
    if report["status"] != "nan":
        return "OK"

    q = report["first_failure"]["quantity"]

    if q == "kappa":
        return "KAPPA_BLOWUP"
    if q in ("rho",):
        return "RHO_DERIVED"
    if q in ("z", "Z_macro", "Z_vec"):
        return "Z_DIVERGENCE"
    if q in ("Omega",):
        return "OMEGA_OVERFLOW"

    return "OTHER"


def classify_directory(dir_path):
    dir_path = Path(dir_path)
    results = Counter()
    per_seed = {}

    for f in dir_path.glob("nan_seed_*.json"):
        data = json.loads(f.read_text())
        cls = classify(data)
        results[cls] += 1
        per_seed[data["seed"]] = cls

    return results, per_seed


if __name__ == "__main__":
    import sys

    d = sys.argv[1]
    summary, mapping = classify_directory(d)

    print("NaN classification summary:")
    for k, v in summary.items():
        print(f"{k:20s} : {v}")
