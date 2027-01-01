"""Independent torus controls. Run with Python 3.10+ and its standard library."""
import cmath
from math import cos, exp, fsum, hypot, log, sqrt, tanh, tau


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Square:
    """Real n-by-n grid stored as rows at fixed x. Unit-norm DFT basis."""

    def __init__(self, n):
        self.n = n
        self.grid = range(n)
        # Negative even-length Nyquist or its positive representative gives the same square.
        freq = [min(k, n - k) for k in self.grid]
        self.radius = [[hypot(k, l) for l in freq] for k in freq]
        self.phase = [[cmath.exp(-1j * tau * ((j * k) % n) / n)
                       for j in self.grid] for k in self.grid]
        # Real-space convolution kernel for the one-axis multiplier k^2.
        self.kernel = [fsum(k * k * z.real for k, z in zip(freq, row)) / n
                       for row in self.phase]

    def transform(self, data):
        def axis(rows):
            return [[sum(z * v for z, v in zip(basis, row)) for basis in self.phase]
                    for row in rows]
        both = axis(zip(*axis(data)))
        return [[z / self.n for z in row] for row in zip(*both)]

    def read(self, data, eps=1e-6):
        coeff = self.transform(data)
        powers = [abs(z)**2 for row in coeff for z in row]
        moment = fsum(r * abs(z)**2 for rr, zz in zip(self.radius, coeff)
                      for r, z in zip(rr, zz))
        return powers, moment / (eps + fsum(powers))

    def step(self, x, psi, kappa=0.05, pin=False, eps=1e-6):
        # L = 1, alpha = 1, dt = .002, beta = .5, scale = 2, tau_renorm = e.
        gain = 0.002 * (1 + 0.5 * tanh(psi))
        def stage(i, j):
            radial = fsum(w * (x[i-d][j] + x[i][j-d]) for d, w in enumerate(self.kernel))
            injection = kappa * tanh(psi * x[i][j] / 2) if not pin or i == 0 else 0
            return x[i][j] - gain * radial + injection
        y = [[stage(i, j) for j in self.grid] for i in self.grid]
        # Parseval permits spatial RMS with a unitary DFT.
        q = fsum(t*t for row in y for t in row) / self.n**2
        factor = exp(1) / sqrt(eps**2 + q)
        return [[factor * t for t in row] for row in y]


def power_gap(a, b):
    return max(abs(x - y) for x, y in zip(a, b)) / max(a)


def initial(j):
    c = [1, 0.5, -0.5, -1, -0.5, 0.5]
    return [[3*c[(x+j) % 6] + 2*c[y % 6] for y in range(24)] for x in range(24)]


def history():
    grid = Square(24)
    x, y = initial(0), initial(1)
    maxima = [0.0]*3
    for n in range(25):
        p, a = grid.read(x)
        q, b = grid.read(y)
        gap = max(abs(t-u) for left, right in zip(x[1:]+x[:1], y)
                  for t, u in zip(left, right))
        maxima = list(map(max, maxima, (gap, abs(a-b), power_gap(p, q))))
        if n in (0, 1, 8, 16, 24):
            print(f"step {n:2d}   Psi {a:.12f}   shifted {b:.12f}")
        if n < 24:
            x, y = grid.step(x, a), grid.step(y, b)
    print("max field / Psi / relative modal error", *(f"{v:.3g}" for v in maxima))
    check(max(maxima) < 1e-10, "translation control")
    x, y = initial(0), initial(1)
    psis = []
    for scale in (1, 1e-5):
        scaled = [[t*scale for t in row] for row in x]
        psi = grid.read(scaled)[1]
        psis.append(psi)
        energy = 3744 * scale**2
        check(abs(psi - 4*energy/(1e-6+energy)) < 1e-12, "fixed epsilon")
    print("Psi at amplitude 1 and 1e-5", *(f"{s:.12f}" for s in psis))
    pinned = [grid.read(grid.step(data, psis[0], pin=True))[0] for data in (x, y)]
    gap = power_gap(*pinned)
    print(f"fixed-column injection, relative power gap after one update {gap:.9g}")
    check(gap > 1e-6, "pinned feature should break the symmetry")


def nonclosure():
    grid = Square(4)
    for kappa in (0, 0.05):
        x = [[v]*4 for v in (1, 0, 0, 0)]
        y = [[v]*4 for v in (0.5, 0.5, 0.5, -0.5)]
        stop = 1 if kappa else 24
        for n in range(stop+1):
            p, a = grid.read(x)
            q, b = grid.read(y)
            gap = power_gap(p, q)
            if n == 0 or not kappa:
                check(gap < 1e-12, "unexpected splitting")
            else:
                check(gap > 1e-6, "tanh should split these powers")
            if n < stop:
                x, y = grid.step(x, a, kappa), grid.step(y, b, kappa)
        print(f"four-site test, kappa={kappa}, step {stop}, relative power gap {gap:.9g}")


def observer():
    grid = Square(24)
    # Evaluate all six relative columns and both endpoint parameters.
    for j in (0, 1):
        x = initial(j)
        coeff = grid.transform(x)[4][0] / 24
        for m in range(-1, 24):
            a = fsum(x[m]) / 48
            check(abs(a - (coeff*cmath.exp(1j*m*tau/6)).real) < 1e-12, "quadrature")
        for n in range(25):
            moment = fsum(x[i][k]*x[i-n][k] for i in grid.grid for k in grid.grid)/576
            check(abs(moment - 2 - 4.5*cos(n*tau/6)) < 1e-12, "shift moments")
    for a in (1.5, 0.75, -0.75, -1.5, 1, -1):
        roots = [-a + sign*cmath.sqrt(a*a-1) for sign in (1, -1)]
        points = []
        for z in roots:
            w = complex(log(abs(z)), cmath.phase(z) % tau) / log(16)
            check(abs(2*a + 2*cmath.cosh(w*log(16))) < 1e-12, "root residual")
            check((abs(w.real) < 1e-12) == (abs(a) <= 1), "axis criterion")
            if a in (1.5, 0.75):
                check(abs(cmath.cosh(24*w*log(2))-1) > 1e-3, "alias should move root")
            points.append(f"{w.real+0.5:.10f}+{w.imag:.10f}i")
        print(f"a={a:5.2f}  s =", " and ".join(sorted(points)))
    print("PASS")


if __name__ == "__main__":
    history()
    nonclosure()
    observer()
