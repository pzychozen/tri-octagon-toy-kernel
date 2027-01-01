"""Independent integer, rational and numerical controls. No external packages."""
from fractions import Fraction as F
from math import isqrt, sin, pi, cos
import cmath
import random

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")


def closest(n):
    u = next(j for j in range(isqrt(n), 0, -1) if n % j == 0)
    return u, n // u


def rectangles(q):
    """Solve q=(v-u)/(uv-1+u+v), with 1<=u<v and K>1, without a K cutoff."""
    a, b = q.numerator, q.denominator
    assert q > 0
    # (b-a-au)*v = (b+a)*u-a > 0, so the range below is exhaustive.
    for u in range(1, (b - a - 1) // a + 1):
        v, r = divmod((b+a)*u-a, b-a-a*u)
        if r or v <= u or u*v <= 2:
            continue
        assert (b-a-a*u)*(a*v+b+a) == b*b-2*a*a
        assert F(v-u, u*v-1+u+v) == q
        yield (u, v), closest(u*v)


def steps(q):
    return [u*v-1 for (u, v), pair in rectangles(q) if (u, v) == pair]


def squared_norm(p):
    return sum(x*x for x in p)


def rational_intensity(x, k, e, g):
    # Directly evaluate real and imaginary coordinates before the norm-preserving kick.
    result = F(0)
    for j, z in enumerate(x):
        gain = 1 + e*(k[j]-squared_norm(z)) - 2*g
        p = [gain*z[r] + g*(x[j-1][r]+x[(j+1)%3][r]) for r in (0,1)]
        result += squared_norm(p)
    return result


def numeric_step(x, k, e, g, strength):
    y = [(1+e*(k[j]-abs(z)**2))*z+g*(x[j-1]+x[(j+1)%3]-2*z)
         for j, z in enumerate(x)]
    angles = list(map(cmath.phase, y))
    return [z*cmath.exp(1j*strength*sum(sin(3*(angles[i]-angles[j]))
             for i in (j-1,(j+1)%3))) for j, z in enumerate(y)]


def edges(fun, w, h, norm):
    total = 0
    for j in range(3):
        change = [(int(j == i)-int((j+1)%3 == i))*h for i in range(3)]
        total += (fun([v+d for v,d in zip(w,change)]) +
                  fun([v-d for v,d in zip(w,change)]) - 2*fun(w))
    return total/(2*h*h*norm)


def check():
    e, g = F(1,20), F(1,5)
    k = list(map(F, ("1", "1.2208964704604097", "6.35310346037241")))
    T = 2*e**2
    A = F(1,12)
    q = T/A
    assert closest(310) == (10,31)
    assert 310*108460 == 3400*9889 == 33622600
    assert F(9889-3400,108460-310) == q
    assert list(rectangles(q)) == [((10,31),(10,31)), ((15,396),(66,90))]
    print("Historical tests, candidate pairs and closest pairs")
    for s in ("0.0001","0.0004","0.0016","0.005","0.02","0.05"):
        print(s, list(rectangles(F(s)/A)))
        assert steps(F(s)/A) == ([309] if s=="0.005" else [])
    print("Matched K for onsite 1/m, 5 <= m <= 50, Fourier entrance")
    controls = {m:steps(F(24,m*m)) for m in range(5,51)}
    print({m:r for m,r in controls.items() if r})
    assert controls[20] == [309] and controls[36] == [41] and controls[40] == []
    powers = [(1-3*g+e*(a-1))**2 for a in k]
    A1 = sum(v*powers[j-1] for j,v in enumerate(powers))/(4*sum(powers)**2)
    print("Area at tick 1", A1, float(A1))
    print("Ratio required at tick 1", T/A1, float(T/A1))
    assert list(rectangles(T/A1)) == []
    assert F(69118,10**6) < T/A1 < F(69119,10**6)
    assert F(3,50)*A1 != T
    x0 = [1,cmath.exp(-2j*pi/3),cmath.exp(2j*pi/3)]
    for l in (0,.37247639460421354, -1.25):
        y = numeric_step(x0, list(map(float,k)), float(e), float(g), l)
        assert all(abs(v-(1-3*g+e*(a-1))*z)<3e-15 for v,a,z in zip(y,k,x0))
    phase_roots = [d for d in range(360) if abs(1+2*cos(d*pi/90))<1e-12]
    assert phase_roots == [60,120,240,300]
    print("Angular samples in degrees",phase_roots)
    rng = random.Random(309)
    worst = 0
    for _ in range(256):
        def r():
            return F(rng.randint(-21,21),17)
        x = [(r(),r()) for _ in range(3)]
        w = [2 + r() for _ in range(3)]
        ep, graph, strength = r(), r(), float(r())
        h = F(rng.randint(3,24),17)
        norm = sum(map(squared_norm,x))
        assert edges(lambda v:rational_intensity(x,v,ep,graph), w,h,norm) == 2*ep**2
        z = [complex(float(a),float(b)) for a,b in x]
        def f(v):
            return sum(abs(y)**2 for y in numeric_step(z,v,float(ep),float(graph),strength))
        err = abs(edges(f,list(map(float,w)),float(h),float(norm)) - float(2*ep**2))
        worst = max(worst,err)
        c = 1.5
        a = numeric_step(z,w,ep,graph,strength)
        b = numeric_step([c*u for u in z],[v*c*c for v in w],ep/(c*c),graph,strength)
        assert max(abs(c*u-v) for u,v in zip(a,b))<1e-12
    assert worst < 1e-10
    print("256 exact rational edge checks passed")
    print("256 floating native-step checks passed, worst absolute transfer error",worst)
    print("256 full-step rescaling checks passed")


if __name__ == "__main__":
    check()
