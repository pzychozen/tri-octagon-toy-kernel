"""Verify the geometric and atomic first collisions by integer enumeration.
Use Python 3.9+ without optional packages. Run python check.py [last_K].
"""
from math import isqrt
import csv
import sys


def predictions(k):
    d = k + 1
    s = next(t for t in range(isqrt(d), 0, -1) if d % t == 0)
    geom = d * (k + s) * (k + d // s)
    euler, u, v = min((i*j*(k+i)*(k+j), i, j)
                      for i in range(2, k) for j in range(i, k)
                      if (i*j) % k == 1)
    return geom, euler, s, d//s, u, v


def direct(k, limit):
    """Count unordered splits and independently multiply all geometric series.
    Each exponent index j refers to the member 1+k*j. No logarithms or floats.
    """
    size = (limit-1)//k + 1
    splits = bytearray(size)
    first = limit+1
    for a in range(k+1, isqrt(limit)+1, k):
        for b in range(a, limit//a+1, k):
            n = a*b
            j = (n-1)//k
            if splits[j]:
                first = min(n, first)
            splits[j] = min(2, splits[j]+1)
    # Whenever an index has zero splits it contributes one Euler factor.
    # Ascending order lets us reuse a, thereby including a^2, a^3 and so on.
    coeff = [0]*size
    coeff[0] = 1
    for j in range(1, size):
        if splits[j]:
            continue
        a = 1+k*j
        for m in range(1, limit//a+1, k):
            coeff[(a*m-1)//k] += coeff[(m-1)//k]
    if min(coeff) < 1:
        raise ArithmeticError("Missing atomic decomposition")
    over = next((1+k*j for j,c in enumerate(coeff) if c>1), None)
    def pairs(n):
        return [(a,n//a) for a in range(k+1, isqrt(n)+1, k)
                if n%a == 0 and (n//a-1)%k == 0]
    if first > limit or over is None:
        raise ArithmeticError(f"No collision through {limit} for k={k}")
    pe = pairs(over)
    if any(splits[(x-1)//k] for pair in pe for x in pair):
        raise ArithmeticError("Found a reducible side at the first overcount")
    return first, over, pairs(first), pe, coeff[(first-1)//k], coeff[(over-1)//k], size


def examine(k):
    geom, euler, s, t, u, v = predictions(k)
    g, e, gp, ep, cg, ce, size = direct(k, euler)
    d, a = k+1, u*v
    if not (g == geom and e == euler and (g == e) == (s > 1)
            and cg == 1 + (s > 1) and ce == 2
            and sum(ep[0])-sum(ep[1]) == k*k
            and gp == [(d,(k+s)*(k+t)), (d+k*s,d+k*t)]
            and ep == [(a,(k+u)*(k+v)), (a+k*u,a+k*v)]):
        raise ArithmeticError((k,g,e,gp,ep,cg,ce))
    return [k,d,g,e,int(g==e),cg,ce,s,t,u,v,*gp[0],*gp[1],*ep[0],*ep[1],size]


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 512
    if last < 3:
        raise SystemExit("last_K must be >= 3")
    rows = [examine(k) for k in range(3,last+1)]
    with open('results.csv', 'w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow("K d G E same coeff_G coeff_E s t u v G_a G_b G_c G_d E_a E_b E_c E_d terms_checked".split())
        writer.writerows(rows)
    print(f"K=3..{last} verified. {sum(r[4] for r in rows)} matches out of {len(rows)}.")
    print(f"{sum(r[-1] for r in rows):,} coefficients checked, including one unit per K.")
    for r in rows:
        if r[0] in (3,4,5,6,8,16,24,32,64,128,256):
            print(f"K={r[0]} G={r[2]} E={r[3]} splits {r[15:17]} {r[17:19]} (u,v)={r[9:11]}")
