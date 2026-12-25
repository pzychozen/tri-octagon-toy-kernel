"""Read-only HISTORY-01 checks. Only JSON, document text and SHA-256 lists are read."""

import argparse
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

PINS = {
    "evidence/figure_table_data.json": "9599384aba94cd4db9a161f8b8d7e9303bc71e3486771a6de13fac173e90d518",
    "evidence/source_identities.json": "778f9c156eac052956d24007bc72a859e79ca89a075d215613e5571195699d80",
    "source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md": "36731895687653fe02e3c10c611f5c777a3d37f21d936fffddc4cfb24df12e38",
}
L01 = "CURRENT_L01"
TERMINAL = {
    "HISTORICAL_THETA_SCALED": ("1.554468", "1.573421", "2.085940", "3.040258", "0.816467"),
    "HISTORICAL_THETA_SOFT": ("1.205126", "1.213402", "1.333129", "2.168388", "0.634243"),
    "HISTORICAL_SIMPLE": ("0.980350", "1.001439", "1.023250", "1.735225", "0.468953"),
    L01: ("1.000000", "1.000000", "1.000000", "1.732051", "0.472442"),
}
WELLS = {
    "HISTORICAL_THETA_SCALED": (1., 1.2208964704604097, 6.35310346037241),
    "HISTORICAL_THETA_SOFT": (1., 1.104941840306724, 2.52053634379122),
    "HISTORICAL_SIMPLE": (.7, 1., 1.3),
    L01: (1., 1., 1.),
}
WINDOW = {"HISTORICAL_THETA_SCALED": 126, "HISTORICAL_THETA_SOFT": 216, "HISTORICAL_SIMPLE": 315}
DISTANCES = {
    "HISTORICAL_THETA_SCALED": ("1.352280", "1.347409"),
    "HISTORICAL_THETA_SOFT": ("0.446378", "0.445636"),
    "HISTORICAL_SIMPLE": ("0.069106", "0.030475"),
}
OLD = set(TERMINAL) - {L01}
LAST = 1024
TOL = Q(1, 10**12)
ROUND = Q(1, 2*10**6)
GATE = "gate_seed"
MISSING = "UNAVAILABLE_AFTER_MEMORY_REFUSAL"


def check(test, *context):
    if not test:
        raise ValueError(context)


def load(root, rel, digest=None, normalize=False):
    path = (root / rel.replace("\\", "/")).resolve()
    check(path.is_relative_to(root.resolve()), "path outside input tree")
    data = path.read_bytes()
    if normalize:
        data = data.replace(b"\r\n", b"\n")
    if digest is not None:
        check(hashlib.sha256(data).hexdigest() == digest, "digest mismatch", rel)
    return json.loads(data) if path.suffix == ".json" else data.decode("utf-8")


def interval(value, error):
    """Exact bounds on the square of a nonnegative length."""
    r = Q(value)
    check(r >= 0, "negative length")
    return max(0, r-error)**2, (r+error)**2


def excerpt(tree):
    here = tree / "papers/KERNEL_HISTORY_AND_COMPARISON"
    fig, ids, paper = [load(here, k, v, True) for k, v in PINS.items()]
    check(fig["source_sha256"] == ids["p3_members"] and len(fig["source_sha256"]) == 23, "index")
    pop = fig["population"]
    for field, v in zip(("eps_hex", "g_hex", "lambda_hex"), (.05, .2, .001)):
        check(fig[field] == v.hex(), field)
    check((fig["seed_id"], fig["horizon"]) == (GATE, LAST), "scope")
    check(pop["inputs"] == 26 and pop["one_success"] == 75 and pop["one_refused"] == 3
          and pop["paired_trajectories"] == 75 and pop["history_mappings"] == 16, "design")
    check(pop["updates"] == 75*LAST and pop["samples"] == 75*(LAST+1), "horizon")
    c = pop["observer_counts"]
    for lane in ("memory", "ema", "C", "staged"):
        check(sum(v for k, v in c.items() if k.startswith(lane+"_")) == pop["samples"], lane)
    check(c["memory_REFUSED"] == 9 and c["memory_"+MISSING] == 9*(LAST-1)
          and c["ema_"+MISSING] == 9*LAST, "stops")
    series = fig["profiles"]
    check(set(series) == set(TERMINAL), "profiles")
    for p, values in TERMINAL.items():
        check(", ".join(values[:3])+" | "+" | ".join(values[3:])+" |" in paper, "terminal row", p)
        check(series[p]["k_hex"] == [x.hex() for x in WELLS[p]], "well tokens", p)
        pts = series[p]["points"]
        check([r["n"] for r in pts] == list(range(LAST+1)), "sample sequence", p)
        for n, r in enumerate(pts):
            check(math.isfinite(float.fromhex(r["m"])), p, n, "memory")
            check(("magnitudes" in r) == (n <= 128 or n == LAST), p, n, "display")
            if p != L01:
                check(0 <= r["aligned"] <= r["raw"]+float(TOL), p, n, "metric order")
                if "magnitudes" in r:
                    lower = math.dist(r["magnitudes"], series[L01]["points"][n]["magnitudes"])
                    check(lower <= r["aligned"]+float(TOL), p, n, "amplitude floor")
        if p in OLD:
            pair = tuple(format(r[k], ".6f") for k in ("raw", "aligned"))
            check(pair == DISTANCES[p] and "/".join(pair) in paper, p, "terminal distances")
        summary = [*r["magnitudes"], math.hypot(*r["magnitudes"]), float.fromhex(r["m"])]
        check([format(x, ".6f") for x in summary] == list(values), "rounding", p)
    print("PASS pinned excerpt, population arithmetic and 4 x 1025 plotted records")
    return fig


def components(row):
    return [(Q(float.fromhex(a)), Q(float.fromhex(b))) for a, b in row["omega"]]


def witness(p, pt, row, control, metric):
    """No floating arg, sin, cos, square root, or cancellation in the distance test."""
    n = row["n"]
    x = components(row)
    check(pt["m"] == row["memory"]["value"], p, n, "EMA")
    mags = [a*a + b*b for a, b in x]
    if "magnitudes" in pt:
        for z, displayed in zip(mags, pt["magnitudes"], strict=True):
            lo, hi = interval(displayed, TOL)
            check(lo <= z <= hi, p, n, "magnitude")
    if n == LAST:
        for z, s in zip(mags+[sum(mags)], TERMINAL[p][:4], strict=True):
            lo, hi = interval(s, ROUND)
            check(lo <= z <= hi, p, n, "terminal magnitude")
        check(abs(Q(float.fromhex(pt["m"])) - Q(TERMINAL[p][4])) <= ROUND, p, n, "terminal memory")
    if p == L01:
        return
    d = metric["difference"]
    check(metric["n"] == n and d["l2"] == pt["raw"] and d["aligned_l2"] == pt["aligned"],
          p, n, "metric tokens")
    y = components(control)
    raw = re = im = 0
    for (a, b), (c, e) in zip(x, y, strict=True):
        raw += (a-c)**2 + (b-e)**2
        re += a*c + b*e
        im += a*e - b*c
    lo, hi = interval(pt["raw"], TOL)
    check(lo <= raw <= hi, p, n, "raw distance")
    # lo <= s - sqrt(rad) <= hi by monotonicity of the square on nonnegative reals.
    s = sum(mags) + sum(a*a+b*b for a, b in y)
    rad = 4*(re*re+im*im)
    lo, hi = interval(pt["aligned"], TOL)
    check(s >= lo and (s-lo)**2 >= rad >= max(0, s-hi)**2, p, n, "aligned distance")


def keyed(rows, keys=("profile", "vector")):
    items = {tuple(row[k] for k in keys): row for row in rows}
    check(len(items) == len(rows), "duplicate keys", keys)
    return items


def same(a, b, *context):
    check(a["status"] == b["status"], *context, "status")
    if a["status"] == "OK":
        check(a["value"] == b["value"], *context, "token")
    return a["status"]


def histories(archive, extra):
    lanes = {"HISTORICAL_STAGED_Z_K": "paper_e_staged_v1",
             "HISTORICAL_COGNITIVE_EMA_Z_H": "paper_e_ema_v1"}
    keys = ("updates", "readout")
    old = keyed(extra("historical_history.json"), keys)
    report = keyed(archive["history_comparison.json"], keys)
    cur = keyed(extra("current_history.json"), ("updates", "initialization"))
    horizons = [0, 1, 2, 8, 16, 64, 256, LAST]
    check(old.keys() == report.keys() == set(product(horizons, lanes)), "history keys")
    for (steps, readout), h in old.items():
        item = report[steps, readout]
        rows = h["rows"] + [h["terminal"]]
        now = cur[steps, "historical_constructor_zero"]["record"]["samples"]
        check(len(rows) == len(now) == steps+1 == item["current_samples"]
              and item["historical_rows"] == steps and item["mapped_rows_and_terminal_exact"],
              "history length", steps, readout)
        time = 0.0
        for n, (r, a) in enumerate(zip(rows, now, strict=True)):
            lane = lanes[readout]
            state, result = a["observer_states"][lane], a["observer_results"][lane]
            omega = [[z["re"]["f64"], z["im"]["f64"]] for z in a["omega"]]
            m = state["m"]["f64"] if state["m"] is not None else None
            obs = {"z": result["z"]["f64"]}
            for key, col in zip("MCT", ("Z_macro", "Z_chiral", "Z_total")):
                obs[key] = [v["f64"] for v in result[col]]
            check(int(a["update_index"]) == int(state["observer_update_count"]) == r["n"] == n
                  and omega == r["omega"] and obs == r["readout"] and m == r["memory"]
                  and int(state["q"]) == n % 12 == r["q"] and state["t"]["f64"] == r["t"] == time.hex(),
                  "history mapping", steps, readout, n)
            if n < steps:
                time += 0.1
        check(item["terminal_time"] == time.hex() and item["multiplication_time"] == (steps*.1).hex(),
              "history terminal time", steps, readout)
    print("PASS 16 constructor histories including all pre-update rows and terminals")


def as_vector(row):
    return [Q(float.fromhex(token)) for pair in row["omega"] for token in pair]


def dist2(x, y):
    return sum((u-v)**2 for u, v in zip(x, y, strict=True))


def small_window(rows):
    # ||y-x|| <= tol*(1+||y||) iff excess <= 2*tol^2*||y||.
    streak = 0
    x = as_vector(rows[0])
    for n, row in enumerate(rows[1:], 1):
        y = as_vector(row)
        s = sum(t*t for t in y)
        excess = dist2(x, y) - TOL**2*(1+s)
        small = excess <= 0 or excess**2 <= 4*TOL**4*s
        streak = streak+1 if small else 0
        if streak == 32:
            return n
        x = y
    return None


def transients(short, insights):
    for p in TERMINAL:
        for n in (16, LAST):
            basis = [short[p, "basis_"+str(j)][n] for j in (1, 2, 3)]
            spread = max(dist2(x, y) for x, y in product(basis, repeat=2))
            reported = insights[p]["starting_channel_pairwise_separation"][str(n)]
            lo, hi = interval(reported, Q(reported)*Q(1, 10**14))
            check(lo <= spread <= hi, p, n, "isolated channels")
            if n == LAST:
                expected = Q(1, 2**52) if p == "HISTORICAL_THETA_SCALED" else 0
                check(spread == expected**2, p, "terminal spread")
        check(float.fromhex(short[p, "gate_global_i"]["m"]) == insights[p]["terminal_m_global_i"],
              p, "rotated memory")
    print("PASS first 32-step windows end at 126, 216, 315 and rotated terminal EMA tokens agree")
    print("NOTE maximum terminal spread for the three basis inputs equals 2^-52 (scaled)")
    print("     This strictly exceeds the rounded printed bound 2.22e-16. Other profiles give zero.")


def packet(root, fig):
    archive = {rel: load(root, rel, sha) for rel, sha in fig["source_sha256"].items()}
    # The four one-step and constructor files only have a local manifest.
    # The pinned evidence separately binds their comparison outcomes.
    manifest = {}
    for line in load(root, "SHA256SUMS.txt").splitlines():
        digest, name = line.split(maxsplit=1)
        check(name not in manifest, "duplicate manifest entry", name)
        manifest[name] = digest

    def extra(name):
        return load(root, name, manifest[name])

    vectors = archive["inputs.json"]["vectors"]
    pop = fig["population"]
    check(len(vectors) == pop["inputs"] and vectors[GATE]["omega"] == fig["omega_hex"], "inputs")
    controls = keyed(archive["one_comparison.json"]["control"])
    hist = keyed(extra("historical_one.json"))
    cur = keyed(extra("current_one.json"))
    check(controls.keys() == hist.keys() == set(product(OLD, vectors)), "first-step keys")
    for key, item in controls.items():
        a, b = hist[key], cur[key]
        check(item["status_equal"] and all(item["observers_agree"].values())
              and a["input"] == b["input"] == vectors[key[1]]["omega"], "first comparison", key)
        for lane in ("staged", "ema", "C"):
            same(a["input_observations"][lane], b["input_observations"][lane], key, lane)
        if key[1] == "overflow":
            check(a["status"] == b["status"] == "REFUSED" and item["both_refused"], "overflow", key)
        else:
            check(a["status"] == b["status"] == "OK" and item["exact_tokens"]
                  and item["prephase_exact_tokens"] and a["omega"] == b["omega"]
                  and a["prephase"] == b["prephase"], "first step", key)
    print("PASS 75 first-step pairs and 3 joint refusals")
    histories(archive, extra)
    report = archive["trajectory_comparison.json"]
    comparisons = keyed(report["controls"])
    old = keyed(archive["historical_trajectory_index.json"])
    current = keyed(archive["current_trajectory_index.json"])
    admitted = set(vectors) - {"overflow"}
    check(old.keys() == comparisons.keys() == set(product(OLD, admitted)), "historical index")
    check(current.keys() == set(product(TERMINAL, admitted)), "current index")
    check(not report["unexpected"] and report["matched_updates"] == pop["updates"]
          and report["matched_samples"] == pop["samples"], "trajectory totals")

    def trajectory(entry):
        rows = load(root, entry["path"], entry["sha256"])
        check(len(rows) == entry["samples"] == LAST+1, entry["path"], "length")
        return rows

    short = {}
    counts = Counter()
    stopped = set()
    control = trajectory(current[L01, GATE])
    for key, entry in sorted(current.items()):
        p, vector = key
        rows = trajectory(entry)
        if p != L01:
            a = trajectory(old[key])
            match = comparisons[key]
            check(match["samples"] == LAST+1 and match["all_tokens_and_statuses_match"]
                  and not match["mismatches"], key, "report")
            check(a[1]["omega"] == hist[key]["omega"] and a[1]["prephase"] == hist[key]["prephase"],
                  key, "first step vs trajectory")
        if vector in {"basis_1", "basis_2", "basis_3", "gate_global_i"}:
            short[key] = {n: as_vector(rows[n]) for n in (16, LAST)}
            short[key]["m"] = rows[-1]["memory"]["value"]
        if vector == GATE:
            if p in OLD:
                check(small_window(rows) == WINDOW[p], p, "first window")
            metrics = archive.get(f"metrics/{p}__gate_seed.json")
            check(p == L01 or len(metrics) == LAST+1, "metrics", p)
        check(rows[0]["omega"] == vectors[vector]["omega"], key, "initial sample")
        time = 0.0
        for n, r in enumerate(rows):
            check(r["n"] == n and r["q"] == n % 12 and r["t"] == time.hex(), key, n, "clock")
            time += .1
            for state in ([r["omega"], r["prephase"]] if n else [r["omega"]]):
                check(len(state) == 3 and all(len(pair) == 2 for pair in state),
                      key, n, "triad size")
                check(all(math.isfinite(float.fromhex(token)) and float.fromhex(token).hex() == token
                          for pair in state for token in pair), key, n, "canonical finite state")
            if p != L01:
                h = a[n]
                for col in ("n", "q", "t", "omega", "prephase"):
                    if col != "prephase" or n:
                        check(h[col] == r[col], key, n, col)
                for lane in ("staged", "ema", "C", "memory"):
                    counts[lane+"_"+same(h[lane], r[lane], key, n, lane)] += 1
                ms = h["memory"]["status"]
                if key in stopped:
                    check(ms == MISSING, key, n, "memory resumed")
                elif ms == "REFUSED":
                    check(n == 1, key, n, "late stop")
                    stopped.add(key)
                else:
                    check(ms == "OK", key, n, "unexpected memory status")
                check((h["ema"]["status"] == MISSING) == (key in stopped), key, n, "dependent EMA")
            if vector == GATE:
                witness(p, fig["profiles"][p]["points"][n], r, control[n], None if p == L01 else metrics[n])
    check(dict(counts) == pop["observer_counts"] == report["counts"], "observer counts")
    check(len(stopped) == 9 and len({v for _, v in stopped}) == 3, "stops")
    print("PASS 175 indexed trajectories, 76875 paired samples and all observer categories")
    print("PASS 3075 raw and aligned distances to absolute tolerance 1e-12 by rational intervals")
    print("PASS exact terminal rounding intervals for all four profiles")
    transients(short, archive["insights.json"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path, help="root of pinned physics checkout")
    parser.add_argument("--p3", type=Path, help="optional local P3 evidence directory")
    args = parser.parse_args()
    fig = excerpt(args.tree)
    if args.p3 is None:
        print("Local P3 records were not supplied. Only the excerpt was checked.")
    else:
        packet(args.p3, fig)


if __name__ == "__main__":
    main()
