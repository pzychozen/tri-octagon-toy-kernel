#!/usr/bin/env python3
"""Reproduce Paper 04 checks using Python 3.8+ and its standard library.

Source: Scale_Invariant Reciprocal_Asymmetry.pdf, 5 November 2025.
The file needs no arguments, network, source PDF or third-party package.
Pair rankings use 60-digit arithmetic. The narrow interval enclosing the
first value is checked separately using integer and rational arithmetic.
The assertions check calculations and explicitly label failed paper claims.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def close(x, y):
    return abs(x - y) < D("1e-52")


def gap(a, b):
    return abs(a / b - b / a)


def theta(a, b):
    return gap(a, b) / (a * b).sqrt()


def pair_table(root, phi, pi, e):
    r = "√" + str(root)
    c = {r: D(root).sqrt(), "φ": phi, "π": pi, "e": e}
    pairs = list(combinations(c, 2))
    values = {p: (gap(c[p[0]], c[p[1]]), theta(c[p[0]], c[p[1]])) for p in pairs}
    order = sorted(pairs, key=lambda p: values[p][1])
    print(f"\nSet containing {r} | six distinct unordered pairs ranked by θ")
    print("pair             Δ                  θ")
    for i, j in order:
        a, b = c[i], c[j]
        raw, norm = values[i, j]
        print(f"{i},{j}       {raw:.12f}     {norm:.12f}")
        check(norm == theta(b, a), "exchange symmetry")
        check(close(norm, abs(a*a-b*b) / ((a*b)*(a*b).sqrt())), "squared form")
        check(theta(a, a) == 0, "zero on diagonal")
        for k in (D("0.5"), D(2), D(10)):
            check(close(gap(k*a, k*b), raw), "rescaling Δ")
            check(close(theta(k*a, k*b), norm / k), "inverse rescaling θ")
    for k in (D("0.5"), D(2), D(10)):
        scaled_order = sorted(pairs, key=lambda p: theta(k*c[p[0]], k*c[p[1]]))
        check(scaled_order == order, "common rescaling must preserve rank")
    if root == 2:
        check(min(pairs, key=lambda p: values[p][0]) == (r, "φ"), "page 3 Δ minimum")
        check(order[0] == ("π", "e"), "page 3 θ minimum")
        print("p. 3 | (φ,e) fails the stated minimum test for both Δ and θ.")
    else:
        check(order == [(r,"φ"), ("π","e"), (r,"e"), ("φ","e"), (r,"π"), ("φ","π")],
              "pp. 4, 6 ranking")
        print("pp. 4, 6 | (√3,e) is third. (φ,e) is fourth.")
    return values


def exact_interval():
    # θ^4 = 1/(27 φ^14). Bound √5 using floor(sqrt(5 * 10^80)).
    # All comparisons in this function use exact integers and fractions.
    scale = 10**40
    m = isqrt(5*scale**2)
    check(m*m < 5*scale**2 < (m+1)**2, "bounds for √5")
    low_phi = Q(scale + m, 2*scale)
    high_phi = Q(scale + m + 1, 2*scale)
    lo, hi = Q("0.08141460461359"), Q("0.08141460461360")
    check(lo**4 < 1/(27*high_phi**14) < 1/(27*low_phi**14) < hi**4,
          "rational certificate for θ")
    check(Q("0.08141") < lo < hi < Q("0.08142") < Q(1,12), "p. 9 interval")
    check(Q(1,12)-lo < Q("0.00193") < Q("0.002"), "pp. 7, 9 bounds")
    print("Exact rational check | 0.08141460461359 < θ < 0.08141460461360")


def fibonacci_checks():
    f = [0, 1]
    for k in range(2, 15):
        f.append(f[-1] + f[-2])
    n = 5
    lhs = f[n+1]**2 - 3*f[n]**2
    check(lhs == -11 and lhs != (-1)**n, "Fibonacci counterexample")
    print(f"p. 7 | F6² − 3 F5² = {lhs}, while (−1)^5 = {(-1)**n}.")
    # If φ^n = u φ + v, then φ^(n+1) = (u+v) φ + u.
    u, v = 0, 1
    for _ in range(14):
        u, v = u + v, u
    check((u, v) == (377, 233), "φ^14 reduction")
    print(f"p. 9 | φ^14 = {u}φ + {v}. Its irrationality rules out rational θ.")


def main():
    with localcontext() as ctx:
        ctx.prec = 60
        pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816")
        phi, e = (1 + D(5).sqrt()) / 2, D(1).exp()
        a = D(3).sqrt()
        pair_table(2, phi, pi, e)
        data = pair_table(3, phi, pi, e)
        t = data["√3", "φ"][1]
        check(close(2-phi, 1/phi**2), "golden ratio identity")
        check(close(t, 1/((D(3)**3).sqrt().sqrt() * (phi**7).sqrt())), "closed form")
        check(close(t**4, 1/(27*phi**14)), "fourth power")
        print("\npp. 4, 6 | scale test for (√3, φ)")
        for k in (D("0.5"), D(1), D(2)):
            print(f"λ = {k}   Δ = {gap(k*a,k*phi):.12f}   mean = {k*(a*phi).sqrt():.12f}"
                  f"   θ = {theta(k*a,k*phi):.12f}")
        print(f"\npp. 8–9 | θ = {t:.18f}    1/12 − θ = {1/D(12)-t:.18f}")
        print(f"Relative difference from 1/12 = {(1-12*t)*100:.12f}%")
        print(f"θ(φ,e) = {theta(phi,e):.12f}    printed θ_lock ≈ 0.244729")
        exact_interval()
        fibonacci_checks()
        print("Checks complete. No physical or dynamical interpretation tested.")


if __name__ == "__main__":
    main()
