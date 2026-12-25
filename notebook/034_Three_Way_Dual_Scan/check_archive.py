"""Independent checks for notebook 034. Run from this directory in the torment environment.
Only the supplied ZIP is read. The original scanner is not imported or executed.
"""
import csv
import io
import math
import zipfile
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 80
eps = mp.mpf("1e-30")
peak = defaultdict(float)
count = Counter()


def record(field, error, tolerance):
    peak[field] = max(peak[field], float(abs(error)))
    assert abs(error) <= tolerance, (field, error)


def contrast(k, exp, lock):
    # For S=4u/v and (u,v) -> (u+m*delta,v+n*delta), factor delta
    # before evaluating the log ratio. This avoids subtracting nearly equal logs.
    d = mp.mpf(10) ** -k
    m = int(exp != 1)
    if lock == "plus":
        u, v, n = mp.pi - 1, mp.pi + 1 - mp.e, 2 if m else -1
    else:
        u, v, n = mp.pi + 1, mp.pi - 1, m
    return mp.log1p(4*d*(n*u-m*v) / (v*(4*(u+m*d) + eps*(v+n*d))))


def rows(z, exp, kind):
    file, = [f for f in z.namelist() if f.split("/")[-1].startswith(f"exp{exp}_")
             and f.endswith(f"_{kind}.csv")]
    with z.open(file) as src, io.TextIOWrapper(src, encoding="utf-8-sig", newline="") as stream:
        yield from csv.DictReader(stream)


def totals(z, exp, kind):
    result = {}
    for row in rows(z, exp, kind):
        key = (int(row["delta_exp"]), row["lock"], row["side"], row["metric"].split("_")[0])
        assert key not in result
        result[key] = row
    return result


def verify_means(rows_k, k, summaries, contrasts):
    for (lock, side), g in rows_k.items():
        for metric in ("logS", "drift"):
            key = (k, lock, side, metric)
            s, c = summaries.pop(key), contrasts.pop(key)
            rate = np.mean([int(r["detect_" + metric]) for r in g])
            assert rate == float(s["detect_rate"]) == float(c["detect_rate"])
            assert float(s["ok_rate"]) == float(c["ok_rate"]) == 1
            assert len(g) == int(c["n_valid"]) == int(s["n_valid_special"]) == int(s["n_valid_control"])
            for label in ("special", "control", "diff"):
                a = np.array([float(r[metric+"_"+label]) for r in g])
                mean = a.mean()
                se = a.std(ddof=1)/math.sqrt(len(a)) if len(a) > 1 else 0.
                for name, value in (("mean", mean), ("ci_lo", mean-1.96*se), ("ci_hi", mean+1.96*se)):
                    logged = float(c[name] if label == "diff" else s[name+"_"+label])
                    record("mean or CI (absolute)", value-logged, 1e-14)
            assert int(c["ci_excludes_zero"]) == int(abs(mean) > 1.96*se)
            count["summary/contrast pairs"] += 1


def verify_geometry(group, exp, k, A, B):
    # Select the first quadrant by symmetry. Compare both ± target rows.
    for label in ("special", "control"):
        a, b = A, B
        if label == "control":
            delta = 10.**(-k)
            a, b = (A, B + delta) if exp == 1 else (A + delta, B - delta)
        theta = 0.5 * np.arccos(b/(a+1))
        expected = {"plus": np.log(4*(a-1)/(a+1-b)), "minus": np.log(4*(a+1)/(a-1))}
        for side in ("pos", "neg"):
            logs = {}
            for lock in ("plus", "minus"):
                rs = group[lock, side]
                logs[lock] = np.array([float(r["logS_"+label]) for r in rs])
                record("log slopes (absolute)", np.max(abs(logs[lock]-expected[lock])), 2e-14)
                xs = np.array([complex(r["x_"+label].replace(" ", "")) for r in rs])
                if lock == "plus":
                    assert (xs == (1 if side == "pos" else -1)).all()
                else:
                    assert (xs.real * (1 if side == "pos" else -1) > 0).all()
                    angle = np.arctan2(abs(xs.imag), abs(xs.real))
                    record("root vs coefficients (radians)", np.max(abs(angle-theta)), 3e-15)
                f = (a*xs**4-b*xs**2+1)/(xs**4-b*xs**2+a)
                record("lock residual", np.max(abs(f-(1 if lock == "plus" else -1))), 2e-14)
                drift = np.array([float(r["drift_"+label]) for r in rs])
                record("logged radial drift", drift.max(), 1e-15)
                record("root radius", np.max(abs(abs(xs)-1)), 1e-15)
            reconstructed = np.arcsin(np.sqrt(8*np.exp(-logs["plus"]-logs["minus"])))
            record("recovered vs logged angle (radians)", np.max(abs(reconstructed-angle)), 3e-15)
            count["angle checks"] += len(angle)


def audit(z, exp):
    summaries, contrasts = (totals(z, exp, kind) for kind in ("summary", "contrasts"))
    n = 1 if exp < 3 else 4096
    rng = np.random.default_rng(0)
    sigma = 1e-6 if exp == 4 else 0
    A = math.pi + rng.normal(0, sigma, n)
    B = math.e + rng.normal(0, sigma, n)
    last = 0
    for k, batch in groupby(rows(z, exp, "per_rep"), lambda r: int(r["delta_exp"])):
        assert k == last+1
        last = k
        group = defaultdict(list)
        for r in batch:
            lock, side = r["lock"], r["side"]
            assert r["ok"] == "1" and int(r["rep"]) == len(group[lock, side])
            assert r["backend"] == ("mp" if k > 20 else "numpy")
            assert r["detect_drift"] == "0"
            if k > 20:
                ref = contrast(k, exp, lock)
                reported = mp.mpf(r["logS_diff_str"])
                assert int(r["detect_logS"]) == int(bool(ref))
                if ref:
                    record("mp nonzero signal (relative)", reported/ref-1, mp.mpf("1e-38"))
                    count["mp nonzero signal"] += 1
                else:
                    record("mp zero residual / delta", reported * mp.power(10, k), mp.mpf("1e-50"))
                    count["mp zero signal"] += 1
                assert float(r["logS_diff"]) == 0
            else:
                scale = max(1., abs(float(r["logS_special"])), abs(float(r["logS_control"])))
                detected = abs(float(r["logS_diff"])) > 50*np.finfo(float).eps*scale
                assert detected == bool(int(r["detect_logS"]))
                if 16 <= k <= 20:
                    assert float(r["logS_diff_str"]) == 0
            group[lock, side].append(r)
            count["replicate rows"] += 1
        assert len(group) == 4 and all(len(rs) == n for rs in group.values())
        if exp == 3:
            assert all(len({(r["x_special"], r["x_control"], r["logS_diff"]) for r in rs}) == 1
                       for rs in group.values())
        if k in (12,13,14):
            print("Exp", exp, "k", k, "detected [plus, minus] of", n,
                  [sum(int(r["detect_logS"]) for r in group[lock, "pos"]) for lock in ("plus","minus")])
        verify_geometry(group, exp, k, A, B)
        verify_means(group, k, summaries, contrasts)
    assert last == (1000 if exp <= 2 else 20) and not summaries and not contrasts


if __name__ == "__main__":
    with zipfile.ZipFile(Path(__file__).with_name("log_runs.zip")) as archive:
        assert archive.testzip() is None
        assert sum(f.endswith(".csv") for f in archive.namelist()) == 12
        for experiment in range(1, 5):
            audit(archive, experiment)
    for name, value in count.items():
        print(name, value)
    for name, value in peak.items():
        print("max", name, f"{value:.6g}")
