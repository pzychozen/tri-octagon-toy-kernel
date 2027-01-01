"""Replay finite Toeplitz bounds. Python 3.10+, standard library only.

    python -B gram_bounds.py path/to/enclosures.json [--extend]

The input is the classical coefficient certificate through lag 64.
Synthetic moments use rational derivatives and a bounded log series.
There are no calls to a zeta evaluator, zero table or numerical solver.
"""
from fractions import Fraction
import importlib.util
from math import comb, factorial
from pathlib import Path
import json
import sys

BITS = 928
U = 1 << BITS


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def up(num, den):
    return -((-num) // den)


def decimal(bounds, digits=12, exponent=0):
    def show(z):
        s = str(abs(z)).zfill(digits + 1)
        return ("-" if z < 0 else "") + s[:-digits] + "." + s[-digits:]
    lo, hi = bounds
    check(lo <= hi, "reversed interval")
    scale = 10 ** (digits + exponent)
    return "[" + show(lo * scale // U) + ", " + show(up(hi * scale, U)) + "]"


def xi_moments(path):
    data = json.loads(Path(path).read_bytes())
    source_bits = data["parameters"]["P"]
    endpoints = data["binary_c_endpoint_numerators"]
    check(len(endpoints) == 65 and source_bits == 1280, "coefficient input")
    den = 1 << (source_bits - BITS)
    h = [(int(a) // den, up(int(b), den)) for a, b in endpoints]
    h[0] = tuple(2 * x for x in h[0])
    check(all(0 <= b - a < (U >> 850) for a, b in h), "coefficient widths")
    return h


def control_moments(a128, n):
    # log(16) = 8 atanh(1/3). Bound the tail after J terms by 9/3^(2J+1).
    J = 310
    lo = sum((8 * U) // ((2*j + 1) * 3**(2*j + 1)) for j in range(J))
    hi = lo + J + up(9 * U, 3**(2*J + 1))
    # d[k] = kth derivative of (4096 exp(2y)-1)/(4096 exp(2y)+128 a exp(y)+1).
    d, coeff = [], []
    left, right = U, U
    for k in range(n + 1):
        left, right = left * lo // U, up(right * hi, U)
        x = Fraction((4096 << k) - int(k == 0))
        for j in range(1, k+1):
            x -= comb(k, j) * ((4096 << j) + a128) * d[k-j]
        d.append(x / (4097 + a128))
        mul = 3**(k+1) * d[k] / factorial(k)
        a, b = sorted([mul.numerator * left, mul.numerator * right])
        coeff.append((a // mul.denominator, up(b, mul.denominator)))
    h = [tuple(2 * x for x in coeff[0])]
    for m in range(1, n+1):
        h.append(tuple(sum(comb(m-1, j-1) * coeff[j][i] for j in range(1, m+1))
                       for i in range(2)))
    return h


def plus(h, g):
    return [(a+c, b+d) for (a, b), (c, d) in zip(h, g)]


def scalar_test(h, failure):
    for j, (a, b) in enumerate(h[1:], start=1):
        if j == failure:
            check(a > h[0][1] or b < -h[0][1], "strict scalar failure")
            return
        check(max(-a, b) < h[0][0], "scalar prefix")
    check(failure is None, "missing scalar failure")


def schur_edges(h, sign, stop):
    # At step n, eliminate indices 1,...,n-1 from the (n+1) by (n+1)
    # comparison matrix. Return v (diagonal) and p (center for the new lag).
    # The lag itself is arbitrary and is never used to compute v and p.
    width = max(b-a for a, b in h)
    row = [a for a, b in h]
    row[0] += sign * (len(h) + 1) * width
    q = [1]
    for n in range(1, stop+1):
        d = q[0]
        e = sum(x*y for x, y in zip(row, q))
        check(d > 0 and e > 0, "comparison pivot")
        for i in range(1, n):
            check(sum(row[abs(i-j)] * x for j, x in enumerate(q)) == 0,
                  "integer projection equations")
        p = -sum(q[j] * row[n-j] for j in range(1, n))
        yield e, p, d
        if n < stop:
            cross = row[n] * d - p
            old = q + [0]
            q = [(e*x - cross*y) // d for x, y in zip(old, reversed(old))]


def summarize(h, stop, failure=None):
    # The endpoint Schur block is [[v, h_n-p], [h_n-p, v]].
    # Both v+p and v-p increase in the positive semidefinite order.
    summary = {}
    for n, (low, high) in enumerate(zip(schur_edges(h, -1, stop),
                                         schur_edges(h, 1, stop)), start=1):
        e, p, d = low
        f, t, g = high
        v = e // d, up(f, g)
        left = (t-f) // g, up(p-e, d)
        right = (p+e) // d, up(t+f, g)
        center = (left[0] + right[0]) // 2, up(left[1] + right[1], 2)
        check(0 < v[0] <= v[1] and left[0] <= left[1] < right[0] <= right[1],
              "strict comparison bounds")
        if n == len(h):
            summary[n] = (v, center, left, right)
            continue
        a, b = h[n]
        endpoints = [(num*U, den) for num in (a-center[1], b-center[0]) for den in v]
        r = min(x // y for x, y in endpoints), max(up(x, y) for x, y in endpoints)
        if n == failure:
            check(r[0] > U or r[1] < -U, "reflection failure")
        else:
            check(-U < r[0] <= r[1] < U, "strict reflection prefix")
        summary[n] = r
    return summary


def actual_next_lag(path, xi):
    # Only requested by --extend. Use a trusted copy of the original certificate.
    source = Path(path).with_name("certify.py")
    spec = importlib.util.spec_from_file_location("xi_source", source)
    cert = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cert)
    cert.K = 65
    c = cert.coefficients()
    check(len(c) == 66 and cert.P == 1280, "extended series")
    den = 1 << (cert.P - BITS)
    h = [(x.lo // den, up(x.hi, den)) for x in c]
    h[0] = tuple(2 * x for x in h[0])
    check(h[:65] == xi, "extended prefix comparison")
    return h[65]


def norm_squared(h, weights):
    return tuple(sum(x*y*h[abs(i-j)][s] for i, x in enumerate(weights)
                     for j, y in enumerate(weights)) for s in range(2))


def main(path, extend):
    xi = xi_moments(path)
    scalar_test(xi, None)
    summary = summarize(xi, 65)
    v, center, left, right = summary[65]
    print("xi: strict scalar and reflection tests through 64")
    print("r_24", decimal(summary[24]), "r_64", decimal(summary[64]))
    print("v_64 * 10^185", decimal(v, exponent=185))
    print("lag 65 left endpoint", decimal(left, 196))
    print("lag 65 right endpoint", decimal(right, 196))
    print("lag 65 center", decimal(center, 196))
    flat = norm_squared(xi, [1]*65)
    triangular = norm_squared(xi, [33-abs(i-32) for i in range(65)])
    check(flat[0]*10000 > 5913575*U, "projected-window bound")
    check(triangular[0]*100 > 20748683*U, "middle comparison bound")
    print("65-term sum squared norm", decimal(flat))
    print("triangular sum squared norm", decimal(triangular))
    for a128, label, failure in [(96, "H(3/4)", None), (192, "H(3/2)", 3)]:
        h = control_moments(a128, 24)
        for name, seq in [(label, h), ("xi * " + label, plus(xi, h))]:
            scalar_test(seq, 5 if failure else None)
            stop = failure or 24
            r = summarize(seq, stop, failure)[stop]
            print(name, "first scalar failure", 5 if failure else "none through 24",
                  "first reflection failure", failure or "none through 24",
                  "r_" + str(stop), decimal(r))
    if extend:
        a, b = actual_next_lag(path, xi)
        check(left[1] < a <= b < right[0], "strict next lag")
        endpoints = [(x*U, y) for x in (a-center[1], b-center[0]) for y in v]
        r = min(x // y for x, y in endpoints), max(up(x, y) for x, y in endpoints)
        check(-U < r[0] <= r[1] < U, "strict next reflection")
        print("actual lag 65", decimal((a,b), 196))
        print("r_65", decimal(r))
        step = 10**184
        check(right[1]-left[0] < U // step, "full width of lag interval")
        shifted = a + U // step, b + up(U, step)
        check(right[1] < shifted[0] <= shifted[1] < xi[0][0], "delayed failure")
        scalar_test(xi + [shifted], None)
        print("reflected polynomial control: first Gram failure 65, scalar passes to 65")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["--extend"]):
        raise SystemExit(__doc__)
    main(sys.argv[1], len(sys.argv) == 3)
