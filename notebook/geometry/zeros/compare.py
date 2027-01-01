"""Check event order and enumerate heights directly in the original unit."""
import csv
from collections import Counter
from itertools import combinations
from math import isqrt, log, sqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O")


def order():
    rows = list(csv.reader((BASE / "progress.csv").read_text().splitlines()))[1:]
    lines = {"eq" + c for c in "ABC"} | {"mean" + c for c in "ABC"}
    for spread, expected in [(0,-3),(36000,-3),(36608,-3),(36609,-2),(37000,-2)]:
        events = [r for r in rows if int(r[0]) == spread]
        ray = [int(r[6]) for r in events if r[4] == "eqA" and int(r[5]) > 0]
        assert sum(ray) == expected
        for X, Y in combinations(sorted(lines), 2):
            w = [r[4] for r in events if r[4] in {X,Y}]
            assert w.count(X) % 2 == w.count(Y) % 2 == 0
            bit = sum(w[:i].count(X) for i,v in enumerate(w) if v == Y) % 2
            for initial in (0,1):
                x, y = initial, 0
                for v in w:
                    if v == X:
                        x ^= 1
                    else:
                        y ^= x
                assert x == initial and y == bit == expected % 2
    print("Five event lists and 15 pairs of lines per list passed")


def first(k):
    u = isqrt(k+1)
    while (k+1) % u:
        u -= 1
    v = (k+1)//u
    return (k+1)*(k+u)*(k+v)


def rank(k, q):
    s = (isqrt(q)-1)//k
    return sum((q//(1+k*i)-1)//k-i+1 for i in range(1,s+1))-1


def direct(k, q):
    # Visit unordered splits directly, including the first split above q
    # in each row as a stopping test. No square root or row length formula.
    mult = Counter()
    a = 1+k
    while a*a <= q:
        b = a
        while a*b <= q:
            mult[a*b] += 1
            b += k
        a += k
    assert mult[q] == 2 and all(n == 1 for t,n in mult.items() if t != q)
    return sorted(mult)


def arithmetic():
    passed = []
    for k in range(2,513):
        q = first(k)
        levels = direct(k,q)
        n = rank(k,q)
        assert n == len(levels) and levels[0] == (k+1)**2
        if k == 8:
            assert q == 33**2 and levels[11:13] == [625,657]
            assert len(levels) == 24 and 33-9 == n
            print("Step eight squared levels",levels)
        if q == (k+1+n)**2:
            passed.append(k)
        if k >= 35:
            j = (k.bit_length()-2)//2
            assert j*k <= 8*n and n <= k.bit_length()*(2*k+6)
            assert (60*(k+1+n)+38*k-1026)**2 <= 3600*q
    assert passed == [8]
    print("Direct products agree with the row count for every step from 2 through 512")
    # Floating-point illustrations only. All comparisons above use integers.
    print("step,rank,rank/(k log k),rank/span")
    for k in (8,12,35,441,9999,999999,1000002,2000005,3000008):
        q = first(k)
        n = rank(k,q)
        print(f"{k},{n},{n/(k*log(k)):.7f},{n/(sqrt(q)-k-1):.7f}")


if __name__ == "__main__":
    order()
    arithmetic()
