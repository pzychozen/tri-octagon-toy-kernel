"""Enclose the classical shifted coefficients through index 64.

Use Python 3.10+ in Command Prompt after conda activate torment.
The only arithmetic is integer arithmetic, with directed rounding.
See CERTIFICATE.md for the analytic bounds.
"""
from dataclasses import dataclass
from math import comb
from pathlib import Path
import json
import sys

P = 1280
U = 1 << P
K, J = 64, 1080
L, T = 420, 280
BASE, GAMMA_N = 32, 208


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def up(x, y):
    return -((-x)//y)


@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    def __post_init__(self):
        require(type(self.lo) is int and type(self.hi) is int and self.lo <= self.hi,
                "invalid dyadic enclosure")

    @staticmethod
    def lift(t):
        if isinstance(t, I):
            return t
        require(type(t) is int, "only integer constants")
        return I(t*U, t*U)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        b = I.lift(other)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-I.lift(other))

    def __rsub__(self, other):
        return I.lift(other) + (-self)

    def __mul__(self, other):
        if type(other) is int:
            return I(self.lo*other, self.hi*other) if other >= 0 else (-self)*(-other)
        b = I.lift(other)
        products = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(products)//U, up(max(products), U))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = I.lift(other)
        require(b.lo > 0, "division needs positive denominator")
        pairs = [(x*U,y) for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(x//y for x,y in pairs), max(up(x,y) for x,y in pairs))

    def square(self):
        a, b = self.lo**2, self.hi**2
        low = 0 if self.lo <= 0 <= self.hi else min(a,b)//U
        return I(low, up(max(a,b), U))

    def widen(self, radius):
        require(radius.lo >= 0, "negative radius")
        return I(self.lo-radius.hi, self.hi+radius.hi)

    def bounds(self, digits=30):
        den = 10**digits
        def fmt(z):
            s = str(abs(z)).zfill(digits+1)
            return ("-" if z < 0 else "") + s[:-digits] + "." + s[-digits:]
        return [fmt((self.lo*den)//U), fmt(up(self.hi*den,U))]


def q(a, b):
    require(type(a) is int and type(b) is int and b>0, "invalid rational")
    return I((a*U)//b, up(a*U,b))


def small_log(x):
    require(U <= x.lo and x.hi <= 2*U, "logarithm range")
    t = (x-1)/(x+1)
    t2, term, ans = t.square(), t, I.lift(0)
    for j in range(L):
        ans += term/(2*j+1)
        term *= t2
    return (2*ans).widen(q(9,4*3**(2*L+1)))


LOG2 = small_log(I.lift(2))


def log_int(n):
    k = n.bit_length()-1
    return k*LOG2+small_log(q(n,1 << k))


def atan_inv(n):
    a = sum(q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(T))
    return a.widen(q(1,(2*T+1)*n**(2*T+1)))


def eta_weights():
    num = (1 << (J+1))-1
    for h in range(J+1):
        if h:
            num -= comb(J+1,h)
        yield h+1, (-1)**h*num
    require(num == 1, "Euler terminal weight")


def eta_and_zeta():
    eta = [I.lift(0)]*(K+2)
    at_int = {n: I.lift(0) for n in range(2,GAMMA_N+1)}
    div = 1 << (J+1)
    for m, w in eta_weights():
        term, ell = q(w,div*m*m), -log_int(m)
        for k in range(K+2):
            eta[k] += term
            term = (term*ell)/(k+1)
        for n in at_int:
            at_int[n] += q(w,div*m**n)
    eta = [e.widen(q(1 << k,1 << J)) for k,e in enumerate(eta)]
    zeta = {n: e.widen(q(1,div))/(1-q(1,1 << (n-1))) for n,e in at_int.items()}
    return eta, zeta


def euler_gamma(zeta):
    n = BASE
    total = sum(q(1,h) for h in range(1,n))-log_int(n)
    for j in range(2,GAMMA_N+1):
        rest = zeta[j]-sum(q(1,h**j) for h in range(1,n))
        total += ((-1)**j*rest)/j
    p = GAMMA_N+1
    return total.widen(q(p-1+n,p*(p-1)*n**p))


def logarithmic_derivative(series):
    out = []
    for k in range(len(series)-1):
        d = (k+1)*series[k+1]-sum(series[j]*out[k-j] for j in range(1,k+1))
        out.append(d/series[0])
    return out


def coefficients():
    eta, zeta = eta_and_zeta()
    gamma = euler_gamma(zeta)
    pi = 16*atan_inv(5)-4*atan_inv(239)
    logpi = LOG2+small_log(pi/2)
    # denominator = 1 - 2^(-1-u)
    denominator = [q(1,2)]
    part = q(1,2)
    for j in range(1,K+2):
        part = (-LOG2*part)/j
        denominator.append(-part)
    e = logarithmic_derivative(eta)
    d = logarithmic_derivative(denominator)
    f = []
    for k in range(K+1):
        g = -(gamma+logpi)/2 if k == 0 else ((-1)**(k+1)*zeta[k+1])/(1 << (k+1))
        f.append((-1)**k*(1+q(1,1 << (k+1))) + e[k]-d[k]+g)
    c = [3*f[0]]
    for m in range(1,K+1):
        c.append(3*sum((3**j*comb(m-1,j-1))*f[j] for j in range(1,m+1)))
    return c


def verify_positive(moments):
    # Lower-endpoint Toeplitz matrix minus a uniform row-sum error.
    n = len(moments)
    delta = n*max(t.hi-t.lo for t in moments)
    a = [t.lo for t in moments]
    a[0] -= delta
    # A recurrence suggests integer test vectors. The direct checks below
    # establish positivity independently of the recurrence's derivation.
    v = [1]
    pivot_floor = 900
    for k in range(n):
        require(v[0] > 0, "first coordinate")
        e = sum(a[j]*v[j] for j in range(k+1))
        require(e > 0, "positive Schur complement")
        require(e*(1 << pivot_floor) > U*v[0], "pivot margin")
        for i in range(1,k+1):
            require(sum(a[abs(i-j)]*v[j] for j in range(k+1)) == 0,
                    "integer test vector does not solve system")
        if k+1 < n:
            cross = sum(a[k+1-j]*v[j] for j in range(k+1))
            old = v+[0]
            v = [(e*x-cross*y)//v[0] for x,y in zip(old, reversed(old))]
    return dict(order=n, binary_scale=P, lower_matrix_diagonal_debit=str(delta),
                lower_schur_pivots_exceed_two_to_power=-pivot_floor)


def verify():
    c = coefficients()
    M = 2*c[0]
    B = M*(6*M-4*c[1]-2*c[2])/3
    require(M.lo > 0 and B.lo > 0, "threshold sign")
    require(max(v.hi-v.lo for v in c) < (U >> 855), "coefficient accuracy")
    E = [( (x-y).square()+(x-z).square()+(y-z).square() )/3
         for x,y,z in zip(c[1:],c[2:],c[3:])]
    require(len(c) == K+1 and len(E) == K-2, "index count")
    # Cross multiplication, using only integer endpoints at common scale.
    require(1000*max(max(abs(v.lo),abs(v.hi)) for v in c[1:]) < 993*M.lo,
            "moment bound")
    require(1000*max(v.hi for v in E) < 424*B.lo, "energy bound")
    return {
        "parameters": dict(P=P,K=K,J=J,L=L,T=T,base=BASE,gamma_n=GAMMA_N),
        "toeplitz": verify_positive([M]+c[1:]),
        "claim": "For 1<=m<=64, |c_m| < 993 M/1000. For 1<=m<=62, E_m < 424 B/1000.",
        "M": M.bounds(), "B": B.bounds(),
        "c_including_c0": [v.bounds() for v in c],
        "E_starting_at_m1": [v.bounds() for v in E],
        "rounding": "Decimal displays round outward. Binary c endpoints use the denominator 2^P.",
        "binary_c_endpoint_numerators": [[str(v.lo), str(v.hi)] for v in c]
    }


if __name__ == "__main__":
    result = verify()
    print(result["claim"])
    print("M", result["M"])
    print("B", result["B"])
    print("Toeplitz order", result["toeplitz"]["order"], "positive definite")
    for key in ("c_including_c0", "E_starting_at_m1"):
        print(key, len(result[key]), "intervals")
    target = Path(__file__).with_name("enclosures.json")
    data = (json.dumps(result, indent=2)+"\n").encode("ascii")
    if sys.argv[1:] == ["--write"]:
        target.write_bytes(data)
    else:
        require(not sys.argv[1:], "usage: certify.py [--write]")
        require(target.read_bytes() == data, "enclosures.json differs from recomputation")
        print("enclosures.json verified byte for byte")
