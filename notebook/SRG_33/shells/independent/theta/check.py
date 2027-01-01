"""Coordinate and theta check. Python 3.11, integer arithmetic only."""
from collections import Counter
from itertools import permutations, product
from math import comb, gcd, isqrt
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import io
import json
import sys

HERE = Path(__file__).resolve().parent
N = 121
UNIT = {0: 1}


def require(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def quotient(a, b):
    x, r = divmod(a, b)
    require(r == 0, ("inexact", a, b))
    return x


def span(gens):
    words = {0}
    for g in gens:
        words |= {w ^ g for w in words}
    return words


def path_family(sign):
    paths = set()
    for vertex, p in product(range(8), permutations(range(3))):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i + 1:])
        if (-1) ** (vertex.bit_count() + inv) == sign:
            z, word = vertex, 1 << vertex
            for i in p:
                z ^= 1 << i
                word |= 1 << z
            paths.add(word)
    return paths


def golay(paths):
    star = span(sum(1 << (u ^ i) for i in (0, 1, 2, 4)) for u in range(8))
    walks = span(paths)
    require(len(star) == len(walks) == 16 and star & walks == {0, 255}, "8-bit codes")
    g = {(a ^ c) | ((b ^ c) << 8) | ((a ^ b ^ c) << 16)
         for a, b, c in product(star, star, walks)}
    weights = Counter(d.bit_count() for d in g)
    require(weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "Golay")
    for j in range(3):
        block = 255 << (8 * j)
        require({d for d in g if (d & block) == d} == {0, block}, "pure block")
    return g


def twist_test(plus, minus):
    counts = Counter()
    for p, b in product(permutations(range(3)), range(8)):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i + 1:])
        sign = (-1) ** (inv + b.bit_count())
        perm = [b ^ sum(((u >> i) & 1) << p[i] for i in range(3)) for u in range(8)]
        for src, dst in [(plus, minus), (minus, plus)]:
            image = {sum(1 << perm[u] for u in range(8) if (w >> u) & 1) for w in src}
            require(image == (src if sign == 1 else dst), "cube path action")
        counts[sign] += 1
    require(counts == {-1: 24, 1: 24}, "cube order")


def add(*terms):
    out = Counter()
    for c, f in terms:
        for i, a in f.items():
            out[i] += c * a
    return {i: a for i, a in out.items() if a}


def times(f, g, limit):
    h = Counter()
    for i, a in f.items():
        for j, b in g.items():
            if i + j <= limit:
                h[i + j] += a * b
    return {i: a for i, a in h.items() if a}


def power(f, k, limit):
    ans = UNIT
    while k:
        if k & 1:
            ans = times(ans, f, limit)
        k >>= 1
        if k:
            f = times(f, f, limit)
    return ans


def extract(f, scale, denom):
    require(all(i % scale == 0 and 0 <= i <= scale * N for i in f), "nonintegral shell")
    return {i // scale: quotient(a, denom) for i, a in f.items()}


def strand(limit, step, residue, twist, moment):
    # Sum over z = residue + step*t with weight twist**t * z**moment.
    f = Counter()
    b = isqrt(limit)
    for z in range(-b, b + 1):
        t, r = divmod(z - residue, step)
        if r == 0:
            f[z * z] += (twist if t % 2 else 1) * z ** moment
    return {i: a for i, a in f.items() if a}


def octad():
    limit = N * 8  # y = z/2, hence n=sum(z_i^2)/8
    scalar = {}
    marked = {}
    for r, twist in product((0, 1), (1, -1)):
        scalar = add((1, scalar), (1, power(strand(limit, 2, r, twist, 0), 8, limit)))
        marked = add((1, marked), (1, power(strand(limit, 2, r, twist, 1), 8, limit)))
    return extract(scalar, 8, 2), extract(marked, 8, 2 ** 8)  # twice the moment


def leech(code, masks):
    # Project using raw v_i=4*t_i + m + 2*d_i without sign simplifications.
    # Each term factors by four counts (d_i, i marked). Simultaneous grouping
    # by weight and intersection avoids iterating over the full integer shell.
    limit = N * 16
    cache = {}

    def local(m, twist, bit, mark, count):
        key = m, twist, bit, mark, count
        if key not in cache:
            f = strand(limit, 4, m + 2 * bit, twist, mark)
            cache[key] = power(f, count, limit)
        return cache[key]

    def evaluate(mask):
        k = mask.bit_count()
        census = Counter((d.bit_count(), (d & mask).bit_count()) for d in code)
        ans = {}
        for (w, j), mult in census.items():
            sizes = [24 - w - k + j, k - j, w - j, j]
            for m, twist in product((0, 1), (1, -1)):
                factors = [local(m, twist, i // 2, i % 2, count)
                           for i, count in enumerate(sizes)]
                if all(factors):
                    f = UNIT
                    for g in sorted(factors, key=len):
                        f = times(f, g, limit)
                    ans = add((1, ans), (mult * twist ** m, f))
        # k=0 gives the scalar, k=12 gives eight times the signed moment.
        require(k in (0, 12), "Leech mask size")
        return extract(ans, 16, 2 if k == 0 else 2 * 8 ** 6 // 8)

    return [evaluate(mask) for mask in masks]


def delta_direct():
    # Independent formal product, no shell inputs.
    d = {1: 1}
    for i in range(1, N):
        factor = {j * i: (-1) ** j * comb(24, j) for j in range(25) if j * i <= N}
        d = times(d, factor, N)
    return d


def divisor_sum(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def hecke(vals, weight):
    tested = 0
    for m in range(1, isqrt(N) + 1):
        for n in range(m, N // m + 1):
            g = gcd(m, n)
            rhs = sum(d ** (weight - 1) * vals[m * n // (d * d)]
                      for d in range(1, g + 1) if g % d == 0)
            require(vals[m] * vals[n] == rhs, ("Hecke", weight, m, n))
            tested += 1
    return tested


def build():
    pos, neg = path_family(1), path_family(-1)
    require(len(pos) == len(neg) == 12 and not pos & neg and 139 in pos, "path families")
    twist_test(pos, neg)
    gp, gm = golay(pos), golay(neg)
    masks = [0, 139 * 0x010101, min(neg) * 0x010101]
    for group, own, other in [(gp, pos, neg), (gm, neg, pos)]:
        require(all(w * 0x010101 in group for w in own), "own support")
        require(all(w * 0x010101 not in group for w in other), "opposite support")
    e, ep = octad()
    l, pp, pn = leech(gp, masks)
    l2, np, nn = leech(gm, masks)
    d = delta_direct()
    d2 = times(d, d, N)
    u = power(e, 3, N)
    require(l == l2 and e.get(0) == l.get(0) == 1 and 1 not in l, "scalar")
    require(l[2] == 196560 and e[1] == 240, "minimum")
    require(ep == d, "octad moment")
    require(pp == nn == add((-3, d2)) and pn == np == {}, "path selector")
    table = io.StringIO()
    w = csv.writer(table, lineterminator="\n")
    w.writerow(["n", "E8", "E8_cubed", "Leech", "physical_three_blocks",
                "sigma3", "sigma11", "tau", "twice_octad_moment",
                "eight_times_positive_path_Gplus", "eight_times_positive_path_Gminus"])
    tau, s3, s11 = {}, {}, {}
    for n in range(1, N + 1):
        a, b, c = e.get(n, 0), u.get(n, 0), l.get(n, 0)
        tau[n] = quotient(b - c, 720)
        s3[n] = quotient(a, 240)
        s11[n] = quotient(91 * b + 600 * c, 65520)
        require(tau[n] == d.get(n, 0), ("tau", n))
        require(s3[n] == divisor_sum(n, 3), ("sigma3", n))
        require(s11[n] == divisor_sum(n, 11), ("sigma11", n))
        physical = 0 if n % 2 else u[n // 2]
        require(0 <= physical <= c, "physical sublattice")
        w.writerow([n, a, b, c, physical, s3[n], s11[n], tau[n], ep.get(n, 0),
                    pp.get(n, 0), np.get(n, 0)])
    checks = {"tau": hecke(tau, 12), "sigma3": hecke(s3, 4), "sigma11": hecke(s11, 12)}
    stats = {"limit_inclusive": N, "positive_shells_checked": N,
             "golay_word_counts": [len(gp), len(gm)], "cube_isometries_checked": 48,
             "paths_per_chirality": len(pos), "representative_masks_hex": [hex(x) for x in masks[1:]],
             "unordered_hecke_pairs_including_one": checks, "tau_121": tau[121],
             "minimum_e8": e[1], "minimum_leech": l[2], "path_moment_times_eight_q2": pp[2],
             "status": "PASS"}
    return {"shells.csv": table.getvalue().encode(), "checks.json":
            (json.dumps(stats, sort_keys=True, indent=2) + "\n").encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="save initial artifacts in this folder")
    options = parser.parse_args()
    built = build()
    for name, data in built.items():
        if options.write:
            (HERE / name).write_bytes(data)
        else:
            require((HERE / name).read_bytes() == data, ("replay differs", name))
        print(sha256(data).hexdigest(), name)
    print(sys.version.split()[0], built["checks.json"].decode().strip())


if __name__ == "__main__":
    main()
