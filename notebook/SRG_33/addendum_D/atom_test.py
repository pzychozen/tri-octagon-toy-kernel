"""First-channel exclusion. Standard Python plus python-flint 0.9.0 only.
Each implicit ordinate is the large increasing-branch root at j = 32768.
No input zero tables, measured traces or arithmetic target moments.
"""
from flint import arb, acb, ctx

J = 32768

def require(test):
    if not test:
        raise ArithmeticError("insufficient separation")

def root(beta, c, d):
    # On t >= 8192, the derivative of the count is at least
    # log(8192/(2*pi))/(2*pi) - c/8192^2 - 3*d/8192^4 > 1.
    def f(t):
        u = t / (2 * arb.pi())
        return u * (u.log() - 1) + beta + c/t + d/t**3 - J
    lo, hi = arb(8192), arb(65536)
    require((lo/(2*arb.pi())).log()/(2*arb.pi()) - c/lo**2 - 3*d/lo**4 > 1)
    require(f(lo) < 0 and f(hi) > 0)
    for _ in range(160):
        mid = (lo+hi)/2
        s = f(mid)
        if s < 0:
            lo = mid
        elif s > 0:
            hi = mid
        else:
            raise ArithmeticError("increase precision")
    require(f(lo) < 0 and f(hi) > 0 and hi-lo < arb(2)**(-140))
    return lo.union(hi)

def check(prec):
    ctx.prec = prec
    pi = arb.pi()
    beta = arb(11)/8
    c = 1/(48*pi)
    d = 7/(5760*pi)
    tests = [
        ("D", 2*pi*J/arb(J).log()),
        ("smooth", root(0,0,0)),
        ("shift", root(beta,0,0)),
        ("shift+c", root(beta,c,0)),
        ("shift+c+d", root(beta,c,d)),
    ]
    print("precision", prec, "bits")
    for name,t in tests:
        z = acb(arb(1)/2,t).zeta()
        require(abs(z) > arb(7)/10)
        print(name, "ordinate", t.str(22), "|zeta|", abs(z).str(14))
    return tests

if __name__ == "__main__":
    a,b = check(256),check(384)
    for (name,t),(label,u) in zip(a,b):
        require(name==label and t.overlaps(u))
    print("PASS. Every first synthetic channel has |zeta| > 0.7.")
