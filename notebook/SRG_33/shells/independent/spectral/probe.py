"""Spectral probe. Run in Command Prompt after conda activate torment.
No precomputed zeros. The finite arithmetic run is numerical, not a certificate.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import mpmath as mp


def log_derivative(a):
    # [u^k] A'(u)/A(u), using only a power series at u=0.
    b = []
    for k in range(len(a)-1):
        v = (k+1)*a[k+1] - mp.fsum(a[i]*b[k-i] for i in range(1,k+1))
        b.append(v/a[0])
    return b


def compute(K, J, dps):
    with mp.workdps(dps):
        # Euler transformation of alternating eta. Integer weights before
        # division by 2^(J+1) avoid subtracting an unstable binomial transform.
        eta = [mp.mpf(0)]*(K+2)
        for h in range(J+1):
            # sum_{j=h}^J binom(j,h) 2^(J-j) = sum_{j=h+1}^{J+1} binom(J+1,j)
            if h == 0:
                num = (1 << (J+1))-1
            else:
                num -= comb(J+1, h)
            x = mp.mpf((-1)**h * num) / ((1 << (J+1)) * (h+1)**2)
            ell = -mp.log(h+1)
            for k in range(K+2):
                eta[k] += x
                x *= ell/(k+1)
        d = [int(k==0) - (-mp.log(2))**k/(2*mp.factorial(k)) for k in range(K+2)]
        e, b = log_derivative(eta), log_derivative(d)
        f = []
        for k in range(K+1):
            val = ((-1)**k*(1+mp.mpf(2)**(-k-1)) + e[k] - b[k]
                   + mp.polygamma(k, 1)/(mp.factorial(k)*2**(k+1)))
            if not k:
                val -= mp.log(mp.pi)/2
            f.append(val)
        # s=2+3z/(1-z). C=3 xi'/xi(s). H=C/(1-z)^2.
        c = [3*f[0]]
        for m in range(1, K+1):
            c.append(3*mp.fsum(comb(m-1,k-1)*3**k*f[k] for k in range(1,m+1)))
        H = [mp.fsum((m+1-k)*c[k] for k in range(m+1)) for m in range(K+1)]
        for m in range(2, K+1):
            assert abs(H[m-2]+H[m]-2*H[m-1]-c[m]) < mp.mpf('1e-70')
        return c


def probe(v):
    x, y, z = v
    mu = (x+y+z)/3
    g = (y+z-2*x, x+z-2*y, x+y-2*z)
    E = sum(t*t for t in g)/9
    P = (x-mu, y-mu, z-mu)
    return E, P, E/(3+E)  # unitary DFT, pilot 1, radius 1, epsilon=0


def exact_test():
    # Sample every phase of a four-periodic cancellation example.
    # R=1 and R=2 have different spectral radii but the same raw shell fractions.
    out = {}
    for R in (Q(1), Q(2)):
        t = [4*(R**j+R**(-j)) if j%4==0 else Q(0) for j in range(24)]
        rows = []
        for j in range(1, 18):
            v = t[j:j+3]
            E, P, psi = probe(v)
            assert sum(x*x for x in P) == E
            assert 3*psi/(1-psi) == E
            assert (E == 0) == (j%4 == 1)
            if E:
                assert E / sum(x*x for x in v) == Q(2, 3)
            if j in (1,2,6,14):
                rows.append(dict(m=j, E=str(E), pilot_psi=str(psi)))
        out[str(R)] = rows
    return out


def run():
    K = 64
    a, b = compute(K, 390, 140), compute(K, 630, 220)
    with mp.workdps(90):
        gap = max(abs(u-v) for u,v in zip(a,b))
        assert gap < mp.mpf('1e-60')
        bound = 2*b[0]
        assert max(abs(t) for t in b[1:]) <= bound
        Es = [probe(b[m:m+3])[0] for m in range(1,K-1)]
        assert max(Es) <= 3*bound**2
        sharp = bound*(6*bound-4*b[1]-2*b[2])/3
        assert max(Es) <= sharp
        return dict(
            method="Euler-transformed eta and log-gamma derivatives at 2",
            mpmath_version=mp.__version__, K=K, settings=[[390,140],[630,220]],
            max_rerun_gap=mp.nstr(gap, 8), M=mp.nstr(bound, 25),
            sample_c={m:mp.nstr(b[m],25) for m in [0,1,2,3,4,8,16,32,64]},
            max_abs_c_over_M=mp.nstr(max(abs(t) for t in b[1:])/bound, 18),
            max_E_over_3M2=mp.nstr(max(Es)/(3*bound**2), 18),
            sharper_threshold_B=mp.nstr(sharp, 25),
            max_E_over_B=mp.nstr(max(Es)/sharp, 18),
            status="Arithmetic values are approximate. Cancellation checks are exact rational.",
            local_controls=exact_test()
        )


if __name__ == '__main__':
    obj = json.dumps(run(), indent=2, sort_keys=True)
    print(obj)
