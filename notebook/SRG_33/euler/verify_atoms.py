"""Finite checks for FIRST_OVERCOUNT.md. Standard library, Python 3.10+."""
from math import gcd, isqrt


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def trades(k):
    for r in range(2, k):
        if gcd(r, k) == 1:
            t = pow(r, -1, k)
            if r <= t:
                yield r*t*(k+r)*(k+t), r, t


def splits(n, k):
    return [(a, n//a) for a in range(1+k, isqrt(n)+1, k) if n % a == 0]


def geometric(k):
    d = k+1
    u = next(a for a in range(isqrt(d), 0, -1) if d % a == 0)
    return d*(k+u)*(k+d//u), u > 1


def first_event(k):
    rows = list(trades(k))
    n,r,t = min(rows)
    check(sum(q == n for q,_,_ in rows) == 1, "tie")
    g,comp = geometric(k)
    check((g == n) if comp else (g < n), "geometric order")
    a = splits(n,k)
    check(a == [(r*t,(r+k)*(t+k)), (r*(k+t),t*(k+r))], "all splits")
    check(all(not splits(x,k) for pair in a for x in pair), "all atoms")
    check(sum(a[0])-sum(a[1]) == k*k, "diameter gap")
    return n,r,t,g,min(x*y for _,x,y in rows)


def corrections(k, bound):
    # First determine all atoms independently by crossing out products.
    atoms = [0]*(bound+1)
    for n in range(1+k,bound+1,k):
        atoms[n] = 1
    for a in range(1+k,isqrt(bound)+1,k):
        for b in range(a,bound//a+1,k):
            atoms[a*b] = 0

    # Multiply in ascending atom order to count multisets of atoms.
    free = [0]*(bound+1)
    free[1] = 1
    for a in range(1+k,bound+1,k):
        if atoms[a]:
            for j in range(1,bound//a+1,k):
                free[j*a] += free[j]

    # Remove the Euler exponent at each n in turn from the monoid series.
    series = [0]*(bound+1)
    for n in range(1,bound+1,k):
        series[n] = 1
    b = {}
    for n in range(1+k,bound+1,k):
        c = series[n]
        if c != atoms[n]:
            b[n] = atoms[n]-c
        for _ in range(abs(c)):
            indices = range(1,bound//n+1,k)
            if c > 0:
                for j in reversed(indices):
                    series[j*n] -= series[j]
            else:
                for j in indices:
                    series[j*n] += series[j]
    check(sum(map(abs,series)) == 1, "Euler elimination")

    # Reapply the correction to the independently counted free series.
    counts = [(i,x) for i,x in enumerate(free) if x > 1]
    for n,c in b.items():
        for _ in range(abs(c)):
            indices = range(1,bound//n+1,k)
            if c > 0:
                for j in reversed(indices):
                    free[j*n] -= free[j]
            else:
                for j in indices:
                    free[j*n] += free[j]
    check(all(x == int(i%k == 1) for i,x in enumerate(free)), "reconstruction")
    return counts,b


def main():
    print("k  geometry-square   overcount  r  t")
    for k in range(3,1001):
        n,r,t,g,small = first_event(k)
        if k in (3,4,5,6,8,10,12,16,336):
            print(k,g,n,r,t)
        if k == 336:
            check((small,n,r,t)==(1345,238918849,41,41), "smallest rt shortcut")
        if k <= 16:
            counts,b = corrections(k,n)
            check(counts == [(n,2)] and b == {n:1}, "independent cutoff")
    print("Checked all first fibres for 3 <= k <= 1000. Independent sieve to n for k <= 16.")
    check(corrections(2,62073)==([],{}), "ordinary odd monoid")
    counts,b = corrections(8,62073)
    check(counts[0]==(1089,2) and list(b.items())[:5]==
          [(1089,1),(1881,1),(3249,1),(3465,1),(4225,1)], "leading terms")
    check(next(x for x in b.items() if x[1]>1)==(21945,2), "first double")
    check(next(x for x in b.items() if x[1]<0)==(62073,-1), "first negative")
    print("H8 first corrections", list(b.items())[:8])
    print("H8 first double exponent (21945, 2), first negative (62073, -1)")
    print("PASS")


if __name__ == "__main__":
    main()
