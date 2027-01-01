"""Finite winding checks from lattice shells via Taylor quadrature.

Run with Python 3.11+ and python-flint==0.9.0. The script reads no data.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from flint import (acb, acb_poly, arb, arb_poly, arb_series, ctx, fmpz_poly)
import json

N, K, D, BITS = 32, 136, 640, 448
ctx.prec = BITS


def require(ok, text):
    if not ok:
        raise ArithmeticError(text)


def coordinate(r, period, phase, limit):
    c = [0] * (limit + 1)
    for t in range(-isqrt(limit) - 1, isqrt(limit) + 2):
        e = (r + period*t)**2
        if e <= limit:
            c[e] += phase if t % 2 else 1
    return fmpz_poly(c)


def shells():
    # Project the sum of the t indices onto a specified parity.
    a = fmpz_poly()
    b = fmpz_poly()
    for phase in (-1, 1):
        for m in (0, 1):
            a += (coordinate(m, 2, phase, 8*N)**8).truncate(8*N + 1)
            f, g = (coordinate(m+j, 4, phase, 16*N) for j in (0, 2))
            for w, count in ((0, 1), (8, 759), (12, 2576), (16, 759), (24, 1)):
                b += (phase**m * count * (f**(24-w)) * (g**w)).truncate(16*N + 1)
    def project(f, stride):
        require(all(not (f[i] % 2 if i % stride == 0 else f[i])
                    for i in range(stride*N + 1)), "parity or energy")
        return [int(f[stride*i] // 2) for i in range(N+1)]
    u = fmpz_poly(project(a, 8))**3
    l = project(b, 16)
    delta, eisenstein = [], []
    # Independent integer coefficient checks by the logarithmic derivative
    # q Delta'/Delta = 1 - 24 sum sigma_1(n) q^n, and by divisor sums.
    def divsum(n, k):
        return sum(d**k for d in range(1, n+1) if n % d == 0)
    for n in range(1, N+1):
        A, L = int(u[n]), l[n]
        tau = (A-L)//720
        require(720*tau == A-L and
                ((n == 1 and tau == 1) or
                 (n > 1 and (n-1)*tau == -24*sum(
                     delta[j-1]*divsum(n-j, 1) for j in range(1,n)))),
                "cusp coefficient")
        require(91*A+600*L == 65520*divsum(n,11), "Eisenstein coefficient")
        delta.append(tau)
        eisenstein.append(arb(91*A+600*L)/691)
    return delta, eisenstein


def error_bound():
    # Constants are justified in the accompanying note.
    C = 3**24 * N**13
    require(C * 10**14 < 10**46, "Cauchy bound")
    shell = Q(4*3**24*(N+1)**12, 400**(N+1))
    far = 2*C*54**11 * Q(1, 10**140)
    local = 8 * Q(8, 7)*10**46 * Q(1, 8**K) * 10**11
    wave = 8 * 2*10**46 * 10**58 * Q(132**D, factorial(D))
    err = 1125*(shell+far+local+wave)
    require(err < Q(1,10**52), "quadrature bound")
    return arb(1)/10**52


def make_polynomials():
    coeff = shells()
    moment = arb_poly([arb(0) if i % 2 else
                       arb(2)/(8**(i+1)*(i+1)) for i in range(K+D)])
    totals = [arb_poly(), arb_poly()]
    invfac = [arb(1)/factorial(k) for k in range(D)]
    for j in range(16):
        x = arb(2*j+1)/8
        ctx.cap = K
        v = arb_series([x, 1])
        q = (-2*arb.pi()*v.exp()).exp()
        growth = (6*v).exp()
        ctx.cap = D
        translate = arb_poly(arb_series([0, x]).exp().coeffs())
        ctx.cap = K
        for i in range(2):
            g = arb_series([])
            for a in reversed(coeff[i]):
                g = (g+a)*q
            g *= growth
            # Convolution with reversed Taylor coefficients yields the
            # centered power moments of the polynomial over [-1/8,1/8].
            z = arb_poly([g[k] for k in range(K-1,-1,-1)]) * moment
            part = arb_poly([z[K-1+k]*invfac[k] for k in range(D)])
            totals[i] += (part * translate).truncate(D)
    out = []
    for i, p in enumerate(totals):
        even = arb_poly([2*p[k] if k % 2 == 0 else 0 for k in range(D)])
        out.append(acb_poly(even if i == 0 else
                            12 + arb_poly([-36, 0, 1])*even))
    return out


def winding(p, err, x0, x1, y0, y1):
    def arc(a, b, depth=0):
        m, r = (a+b)/2, abs(b-a)/2
        shifted = p(acb_poly([m, 1])).coeffs()
        spread = arb(0)
        for v in shifted[:0:-1]:
            spread = (spread + abs(v)) * r
        if abs(shifted[0]) > spread + err:
            theta = (p(b)/p(a)).arg()
            if abs(theta) < arb.pi():
                return theta
        require(depth < 28, "unresolved arc")
        return arc(a, m, depth+1) + arc(m, b, depth+1)

    a, b, c, d = (acb(x0, y0), acb(x1, y0), acb(x1, y1), acb(x0, y1))
    n = (arc(a,b) + arc(b,c) + arc(c,d) + arc(d,a))/(2*arb.pi())
    k = n.unique_fmpz()
    require(k is not None and k >= 0, "winding")
    return int(k)


def propose(p, z):
    # This Newton iteration only proposes a box. All counts use winding.
    dp = p.derivative()
    for _ in range(24):
        if not (z.is_finite() and abs(z) < 34 and abs(dp(z)) > 0):
            break
        candidate = (z-p(z)/dp(z)).mid()
        if abs(candidate-z) < arb(1)/10**18:
            z = candidate
            break
        z = candidate
    return z


def run(p, shift, err):
    scale = 10**18
    radius = arb(1)/10**16
    boxes = []

    def scan(lo, hi, n, depth=0):
        if not n:
            return
        require(depth < 12, "root proposal failed")
        if n == 1:
            z = propose(p, acb(shift+arb(3)/8, (lo+hi)/2))
            if z.is_finite() and abs(z) < 34:
                X, Y = (int((a*scale + arb(1)/2).floor().unique_fmpz())
                        for a in (z.real-shift,z.imag))
                x, y = arb(X)/scale, arb(Y)/scale
                if (0 < x-radius and x+radius < 1 and
                        lo < y-radius and y+radius < hi and
                        winding(p, err, shift+x-radius, shift+x+radius,
                                y-radius, y+radius) == 1):
                    require(2*X == scale, "asymmetric box")
                    boxes.append(f"{Y//scale}.{Y%scale:018d}")
                    return
        mid = (lo+hi)/2
        left = winding(p, err, shift, shift+1, lo, mid)
        require(left <= n, "subrectangle count")
        scan(lo, mid, left, depth+1)
        scan(mid, hi, n-left, depth+1)

    counts = {}
    for height in (16, 18, 32):
        counts[str(height)] = winding(p, err, shift, shift+1, 0, height)
    scan(arb(0), arb(32), counts["32"])
    for height, n in counts.items():
        require(n == sum(Q(y)+Q(1,10**16) < int(height) for y in boxes) and
                all(abs(Q(y)-int(height)) > Q(1,10**16) for y in boxes),
                "coverage")
    return dict(counts=counts, center_y=boxes)


def controls(delta, e, err):
    # Completed transforms of the two individual lattices, and a convex mix.
    # Search a coarse integer grid for examples. No completeness claim.
    controls = {}
    cusp = acb_poly([-36, 0, 1])*delta
    scale = 10**18
    rad = arb(1)/10**16
    def point(z):
        return int((z*scale + arb(1)/2).floor().unique_fmpz())
    def display(k):
        return f"{k//scale}.{k%scale:018d}"
    for name, wt in (("E8_cubed", arb(1)), ("Leech", arb(0)),
                     ("mix_9_59", arb(9)/68)):
        c = 720*wt-arb(65520)/691
        p = e+c*cusp
        require((1 + 1125*abs(c))*err < arb(1)/10**45, "control bound")
        real_pair = name == "mix_9_59"
        seeds = ([acb(arb(1)/4)] if real_pair else
                 (acb(x, y) for y in range(1, 33) for x in range(1, 7)))
        for seed in seeds:
            z = propose(p, seed)
            if not (z.is_finite() and 0 < z.real < 6 and
                    abs(z.imag) < 32 and abs(p(z)) < arb(1)/10**30):
                continue
            X, Y = point(z.real), point(z.imag)
            x, y = arb(X)/scale, arb(Y)/scale
            if not (rad < x and x+rad < 6 and abs(y)+rad < 32
                    and ((Y == 0 and x+rad < arb(1)/2) if real_pair else y > rad)):
                continue
            for sign in (-1, 1):
                require(winding(p, arb(1)/10**45, sign*x-rad, sign*x+rad,
                                y-rad, y+rad) == 1, "control count")
            controls[name] = {"u_real_centers": [display(6*scale-X),
                                                 display(6*scale+X)],
                              "height": display(Y)}
            break
        require(name in controls, "control not found")
    # On real |w| <= 1/2, the exact cusp factor (w^2-36) M_D(6+w)
    # is negative. Check just the two worst endpoints in the parameter c.
    require((e+(arb(12)/25)*cusp)(0).real > arb(1)/10000 + arb(1)/10**45,
            "mixture lower margin")
    require((e+(arb(9)/25)*cusp)(arb(1)/2).real < -arb(3)/10000 - arb(1)/10**45,
            "mixture upper margin")
    controls["real_pair_coefficient_interval"] = ["9/25", "12/25"]
    return controls


if __name__ == "__main__":
    error = error_bound()
    delta, zeta = make_polynomials()
    output = {"bits": BITS, "shells": N, "center_x": "0.5",
              "half_width": "1e-16", "analytic_error": "1e-52",
              "Delta": run(delta, -arb(1)/2, error),
              "zeta": run(zeta, arb(5), error),
              "control_error": "1e-45",
              "controls": controls(delta, zeta, error)}
    print(json.dumps(output, indent=2))
