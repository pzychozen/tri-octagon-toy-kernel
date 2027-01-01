"""Independent 3B crossing certificate using the seven-variable orbit enclosure."""
import argparse
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without Python optimization")

# The public layout is geometry/{exchange,zeros/arb}. For a separate checkout
# supply the trusted path containing the exchange study and its native verifier.
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--exchange", type=Path, default=Path(__file__).resolve().parents[2] / "exchange")
args = parser.parse_args()
source = args.exchange.resolve() / "native"
if not (source / "certify.py").is_file():
    parser.error("Specify the sibling exchange directory with --exchange")
sys.path.insert(0, str(source))
from certify import A, Z, W, stage, isolate, rot

seed = json.loads((source / "seeds.json").read_bytes())[1]
assert seed["period"] == 3
states, _, _ = isolate(seed["guess"], 3)
labels = ("muA", "=A", "muB", "=B", "muC", "=C")
roots = (Z(1), W, W.conjugate())
knot = list(map(Q, ("0", "1/18", "4/9", "1/2", "5/9", "17/18", "1")))
legs = ((0, 18), (1, 0), (9, -18), (-9, 18), (-1, 0), (18, -18))


def num(x):
    return A(x.numerator) / x.denominator


def interval(x, y):
    return num(x).union(num(y))


def sign(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def cross(x, y):
    return (x.conjugate() * y).imag


def modes(z):
    return tuple((z[0] + u*z[1] + u.conjugate()*z[2])/3 for u in roots[1:])


def weight(j, t):
    if j == 1 or j == 4:
        return A(1 if j == 1 else -1), A(0), A(0)
    # Cubic S(r)=r^2(3-2r). W(t) in four transition panels.
    c, k = legs[j]
    r = c + k*t
    o = 1 if j < 3 else -1
    return o*r*r*(3-2*r), o*6*k*r*(1-r), o*6*k*k*(1-2*r)


def project(i, z):
    z = z * roots[i//2]
    return z.real if i % 2 == 0 else z.imag


class Amplitude:
    """a=a0+t*u-s*e, b=b0+t*v-s*e, s=d*W(t)."""
    def __init__(self, z, p):
        h = [y-x for x, y in zip(z, p)]
        self.a, self.b = modes(z)
        self.u, self.v = modes(h)
        self.e = h[0]/3
        a,b,u,v,e = self.a, self.b, self.u, self.v, self.e
        B,V,E = b.conjugate(), v.conjugate(), e.conjugate()
        coeff = [a*B, u*B+a*V, -e*B-a*E, u*V, -e*V-u*E, e*E]
        self.poly = [tuple(project(i,18*c) for c in coeff) for i in range(6)]

    def at(self, i, j, t, d):
        w, dw, ddw = weight(j, t)
        s, ds, dds = d*w, d*dw, d*ddw
        C,L,M,P,R,H = self.poly[i]
        f = C+t*(L+P*t)+s*(M+R*t+H*s)
        fs = M+R*t+2*H*s
        ft = L+2*P*t+R*s+fs*ds
        fd = fs*w
        ftt = 2*(P+R*ds+H*ds*ds)+fs*dds
        return f, ft, fd, ftt

    def line(self, i, j, t, d):
        return self.at(i, j, t, d)[:2]


class Kick:
    def __init__(self, p, k):
        self.p, self.k = p, k

    def line(self, i, j, t, d):
        z = [x*rot(t*r) for x,r in zip(self.p,self.k)]
        a, b = modes(z)
        da, db = modes([x*Z(0,r) for x,r in zip(z,self.k)])
        f = 18*a*b.conjugate()
        ft = 18*(da*b.conjugate()+a*db.conjugate())
        return project(i, f), project(i, ft)


ticks = []
for start in states[:-1]:
    pre, angles = stage(start)
    ticks.append((Amplitude(start,pre), Kick(pre,angles)))


def events(d, bits=36):
    result = []
    for tick, pair in enumerate(ticks, 1):
        for part, path in enumerate(pair):
            hits = []

            def visit(i, j, left, right, depth):
                assert depth < 88
                t = interval(left, right)
                f, ft = path.line(i,j,t,d)
                if sign(f):
                    return
                if sign(ft):
                    start = sign(path.line(i,j,num(left),d)[0])
                    stop = sign(path.line(i,j,num(right),d)[0])
                    assert start != 0 and stop != 0
                    if start == stop:
                        return
                    if right-left < Q(1,2**bits):
                        companion = sign(path.line(i^1,j,t,d)[0])
                        if companion:
                            hits.append((left,right,i,companion,sign(ft)))
                            return
                mid = (left+right)/2
                visit(i,j,left,mid,depth+1)
                visit(i,j,mid,right,depth+1)

            for i in range(6):
                for j in range(6 if not part else 1):
                    l,r = (Q(0),Q(1)) if part else knot[j:j+2]
                    visit(i,j,l,r,0)
            hits.sort()
            assert all(x[1] < y[0] for x,y in zip(hits,hits[1:]))
            result.extend((tick, part, *hit) for hit in hits)
    return result


# Cover [0,1] x [0,1/27]. Separate two small rectangles in which
# the stationary point is unique, with an independently enclosed minimum.
cap = Q(1,27)
fold_boxes = {1: (Q("0.448177"), Q("0.036250")), 2: (Q("0.448105"), Q("0.035707"))}


def exclude(path, i, j, l, r, lo, hi, depth=0):
    """Return number of rectangles certifying that (F,F_t) never vanishes."""
    assert depth <= 82
    t = interval(l,r)
    d = interval(lo,hi)
    f,ft,fd,_ = path.at(i,j,t,d)
    if sign(f) or sign(ft):
        return 1
    mid, m = (l+r)/2, (lo+hi)/2
    fc = path.at(i,j,num(mid),num(m))[0]
    if sign(fc + ft*(t-num(mid)) + fd*(d-num(m))):
        return 1
    if r-l > hi-lo:
        return (exclude(path,i,j,l,mid,lo,hi,depth+1) +
                exclude(path,i,j,mid,r,lo,hi,depth+1))
    return (exclude(path,i,j,l,r,lo,m,depth+1) +
            exclude(path,i,j,l,r,m,hi,depth+1))


def fold(path, tick, l, r, lo, hi):
    # The rotated imaginary test for C has a strict interior minimum
    # which decreases strictly as d increases. Its companion is positive.
    def test(t,d):
        return path.at(5,2,t,d)
    t,d = interval(l,r),interval(lo,hi)
    _,_,fd,ftt = test(t,d)
    assert fd < 0 and ftt > 0
    assert test(num(l),d)[1] < 0 and test(num(r),d)[1] > 0
    assert path.at(4,2,t,d)[0] > 0

    def minimum(d):
        a,b = l,r
        for _ in range(78):
            m = (a+b)/2
            direction = sign(test(num(m),d)[1])
            assert direction
            if direction > 0:
                b = m
            else:
                a = m
        center = interval(a,b)
        return center,test(center,d)[0]
    assert minimum(num(lo))[1] > 0 and minimum(num(hi))[1] < 0
    for _ in range(54):
        m = (lo+hi)/2
        side = sign(minimum(num(m))[1])
        assert side
        if side > 0:
            lo = m
        else:
            hi = m
    # Tighten the time for the entire certified parameter bracket.
    d = interval(lo,hi)
    for _ in range(70):
        m = (l+r)/2
        direction = sign(test(num(m),d)[1])
        if not direction:
            break
        if direction > 0:
            r = m
        else:
            l = m
    t = interval(l,r)
    assert r-l < Q(1,10**18)
    print("Tangency update",tick,"d",d.str(20),"time",t.str(20),
          "F_d",fd.str(5),"F_tt",ftt.str(5))
    return d


def certify_folds():
    count = 0
    folds = {}
    for tick,(path,_) in enumerate(ticks,1):
        for i in range(6):
            for j,(l,r) in enumerate(zip(knot,knot[1:])):
                if (i,j) == (5,2) and tick in fold_boxes:
                    mid,lo = fold_boxes[tick]
                    u,v,hi = mid-Q(5,10**6),mid+Q(5,10**6),lo+Q(1,10**6)
                    assert l < u < v < r and 0 < lo < hi < cap
                    folds[tick] = fold(path,tick,u,v,lo,hi)
                    boxes = [(l,u,Q(0),cap),(v,r,Q(0),cap),
                             (u,v,Q(0),lo),(u,v,hi,cap)]
                else:
                    boxes = [(l,r,Q(0),cap)]
                for box in boxes:
                    count += exclude(path,i,j,*box)
    assert 0 < folds[2] < A("0.036") < folds[1] < A("0.036608")
    print("Other amplitude rectangles excluding a double root",count)


def merger():
    slopes = []
    for tick,(p,_) in enumerate(ticks,1):
        for mode,(a,u) in enumerate(((p.a,p.u),(p.b,p.v))):
            den = cross(u,p.e)
            assert sign(den)
            t = -cross(a,p.e)/den
            d = -cross(a,u)/den   # This is s=dW(t) until W=1 is proved.
            if (tick,mode) != (2,0):
                assert abs(d) > num(cap)
                continue
            assert num(knot[1]) < t < num(knot[2])
            assert A("0.036608") < d < A("0.036609")
            b = p.b+t*p.v-d*p.e
            assert abs(b)>0
            print("Common merger d",d.str(22),"time",t.str(22),
                  "squared side",(3*abs(b)**2).str(20))
            for i in (5,2,1,4,3,0):
                _,ft,fd,_ = p.at(i,1,t,d)
                assert sign(ft)
                slope = -fd/ft
                assert not slopes or slope > slopes[-1]
                slopes.append(slope)
                print("Event",labels[i],"slope",slope.str(14))
            _,xt,xd,_ = p.at(0,1,t,d)
            _,yt,yd,_ = p.at(1,1,t,d)
            assert xt*yd-xd*yt < 0
            print("Jacobian determinant",(xt*yd-xd*yt).str(16))
            g = xt*xt + yt*yt
            amp = (A(2)/3)*((xd*yt-xt*yd)/g.sqrt()).sqrt()
            shift = -(xt*xd + yt*yd)/g
            print("Minimum separation coefficient",amp.str(18),
                  "minimizing progress derivative",shift.str(18))
            print("At the merger, time coefficient",(A(2)/3*g.sqrt().sqrt()).str(18))


def report(n):
    seq = events(num(Q(n,10**6)), bits=44)
    word = [(tick,part,i,r,s) for tick,part,l,h,i,r,s in seq]
    gold = [s for tick,part,i,r,s in word if i==1 and r>0]
    counts = tuple(sum(1 for row in word if row[0]==j) for j in (1,2,3))
    print("Spread in millionths",n,"events",len(seq),"updates",counts,
          "gold",gold,"winding",sum(gold))
    print(" ".join(labels[i]+("+" if r>0 else "-")+("+" if s>0 else "-")
                   for tick,part,i,r,s in word))
    for i in range(6):
        for ray in (-1,1):
            # Rotations preserve orientation. On a real-axis crossing
            # use sign(x dy), on an imaginary-axis crossing sign(-y dx).
            tally = sum(r*s*(-1 if i%2==0 else 1) for _,_,j,r,s in word
                        if i==j and r==ray)
            assert tally == sum(gold)
    return word


certify_folds()
merger()
a,b,c,d,e = [report(n) for n in (0,36000,36608,36609,37000)]


# Compare complete ordered lists, retaining the update and leg of each event.
def count(word):
    return tuple(sum(row[0] == k for row in word) for k in (1,2,3))


assert list(map(count,[a,b,c,d,e])) == [
    (12,12,12),(12,14,12),(14,14,12),(14,14,12),(14,14,12)]
assert b == a[:17] + [(2,0,5,1,-1),(2,0,5,1,1)] + a[17:]
assert c == b[:5] + [(1,0,5,1,-1),(1,0,5,1,1)] + b[5:]
assert c[:14] == d[:14] and c[20:] == d[20:] and d == e
assert [i for _,_,i,_,_ in c[14:20]] == [0,3,4,1,2,5]
assert d[14:20] == [(tick,part,i,-r,s) for tick,part,i,r,s in reversed(c[14:20])]
print("Confirmed two insertions and reversal of events 15 through 20.")
