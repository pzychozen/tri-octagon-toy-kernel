"""Second validation of the relative cycles. Reads seed guesses plus M2/M3
receipts only. No imports from the orbit finder or the original verifier."""
import json
import sys
from fractions import Fraction
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
B = Path(__file__).resolve().parents[1]
for location in [B / "deps"]:
    if location.exists():
        sys.path.insert(0, str(location))
from flint import arb as R, acb as C, arb_mat as Matrix, ctx
ctx.prec = 352
I = C(0,1)
def load(path):
    return json.loads((B / path).read_text(encoding="utf8"))
def arb(q):
    r = Fraction(q)
    return R(r.numerator)/r.denominator
cert = load("premises/m2_accepted_certificate.json")["integer_interval_certificate"]
host = [R(int(row["lo_numerator"])).union(R(int(row["hi_numerator"]))) /
        2**row["denominator_power_of_two"] for row in cert["host_box"]]
ll, hh = map(arb, load("premises/m3_accepted_support.json")["values"]["exact_receipts"]["lambda_parameter"])
lam = ll.union(hh)
k = list(map(arb, ("1","1.2208964704604097","6.35310346037241")))

def stage(z):
    p = [v*(1+(a-abs(v)**2)/20)+(z[j-1]+z[(j+1)%3]-2*v)/5
         for j,(v,a) in enumerate(zip(z,k))]
    assert all(v.real > 0 or abs(v.imag)>0 for v in p)
    th = [v.arg() for v in p]
    d = [[3*(y-x) for y in th] for x in th]
    angles = [lam*sum(t.sin() for t in r) for r in d]
    return p,d,angles

def advance(z,cols):
    p,d,angles = stage(z)
    turn = [(I*t).exp() for t in angles]
    def differential(v):
        r = [v[j]*(1+(k[j]-abs(z[j])**2)/20)
             -z[j]*(z[j].real*v[j].real+z[j].imag*v[j].imag)/10
             +(v[j-1]+v[(j+1)%3]-2*v[j])/5 for j in range(3)]
        a = [(u/y).imag for u,y in zip(r,p)]
        dt = [3*lam*sum(d[j][m].cos()*(a[m]-a[j]) for m in range(3)) for j in range(3)]
        return [u*(s+I*t*y) for u,s,t,y in zip(turn,r,dt,p)]
    return [u*v for u,v in zip(p,turn)], [differential(v) for v in cols]

# Three real coordinates and imaginary coordinates 1,2. Channel 0 is real.
def vec(x):
    return [C(x[0]), C(x[1],x[3]), C(x[2],x[4])]
def pack(z):
    return [v.real for v in z]+[v.imag for v in z[1:]]
def basis():
    return [[C(int(j==i),int(j+3==i)) for j in range(3)] for i in range(6)]
def evaluate(x,n):
    z = vec(x)
    data = [z]
    init = basis()
    cols = init
    for _ in range(n):
        z, cols = advance(z,cols)
        data.append(z)
    a = data[0]
    # |F^n_0|^2=x0^2 and x0 F^n_j=F^n_0 xj for j=1,2
    f = [C(abs(z[0])**2 - x[0]**2)] + [x[0]*z[j]-z[0]*a[j] for j in [1,2]]
    def residual_col(v,b):
        fr = 2*((z[0].conjugate()*v[0]).real-x[0]*b[0].real)
        return [C(fr)] + [b[0]*z[j]+x[0]*v[j]-v[0]*a[j]-z[0]*b[j] for j in [1,2]]
    deriv = [pack(residual_col(cols[j],init[j])) for j in (0,1,2,4,5)]
    return Matrix([[t] for t in pack(f)]),Matrix(deriv).transpose(),data,cols

def rowsum(M):
    return max(sum(abs(M[i,j]) for j in range(M.ncols())).upper() for i in range(M.nrows()))
def isolate(case):
    n = case["period"]
    x = [arb(str(case["guess"][j])) for j in (0,1,2,4,5)]
    for _ in range(6):
        f,J,_,_ = evaluate(x,n)
        dx = J.solve(f)
        x = [(t-dx[j,0]).mid() for j,t in enumerate(x)]
    eps = R(2)**-116
    cube = [v+R(0,eps) for v in x]
    f,J,_,_ = evaluate(x,n)
    _,K,orbit,columns = evaluate(cube,n)
    V = J.inv()
    D = Matrix([[V[i,j].mid() for j in range(5)] for i in range(5)])
    E = Matrix([[int(i==j) for j in range(5)] for i in range(5)])-D*K
    q,b = rowsum(E),rowsum(D*f)
    assert q < R(1)/2 and b < eps/4 and cube[0]>0
    # Enlarge the box for a local uniqueness check independent of
    # the very small validation radius. Keep the same center and inverse.
    for bits in (27,30,33,36,39,42,45,48,51,54,57,60,90,116):
        wide = [v+R(0,R(2)**(-bits)) for v in x]
        _,K2,_,_ = evaluate(wide,n)
        G = Matrix([[int(i==j) for j in range(5)] for i in range(5)])-D*K2
        if rowsum(G)<R(1)/2:
            break
    assert rowsum(G)<R(1)/2 and wide[0]>0
    assert all(any(abs(abs(x)-abs(y))>0 for x,y in zip(orbit[0],a)) for a in orbit[1:-1])
    assert all(abs(t)>0 for z in orbit for t in z)
    alpha = orbit[-1][0].arg()
    assert abs(alpha)>0 and abs(alpha)<R.pi()
    u = (-I*alpha).exp()
    tr = sum((columns[j][j]*u).real+(columns[3+j][j]*u).imag for j in range(3))
    assert abs(tr)>6
    return orbit,alpha,tr,q,b/eps,bits

def anchor(z):
    return sum(u*v for u,v in zip(host,z))
def gauge(z):
    h=anchor(z)
    assert abs(h)>0
    return [x*h.conjugate()/abs(h) for x in z]
def delta(z):
    return -sum((z[j]-z[j-1])**2 for j in range(3))/9
def quantities(z):
    # Evaluate the discriminant by differences of the sites independently
    # of the two harmonic coordinates. Positive real denominators drop out.
    x = z[0]-(z[1]+z[2])/2
    y = I*(z[1]-z[2])*R(3).sqrt()/2
    a,b = (x+y)/3,(x-y)/3
    v=anchor(z).conjugate()
    return [a*v,b*v,delta(z)*v*v,a*b.conjugate()]

def side(x):
    assert abs(x)>0
    return int(x>0)
def rays(f,lo=R(0),hi=R(1),depth=0):
    # Strict sign for one Cartesian component throughout each closed
    # subarc excludes the origin and fixes a half-plane. Count the net
    # crossing of the positive real ray after one fixed rotation.
    def evalat(t):
        return [C(1,2)*z for z in f(t)]
    assert depth<55
    left,right = evalat(lo),evalat(hi)
    assert all(abs(z.imag)>0 for z in left+right)
    box=evalat(lo.union(hi))
    if all(abs(z.real)>0 or abs(z.imag)>0 for z in box):
        counts=[(side(y.imag)-side(x.imag)) if z.real>0 else 0
                for x,y,z in zip(left,right,box)]
        return counts,1
    mid=(lo+hi)/2
    first,n=rays(f,lo,mid,depth+1)
    last,m=rays(f,mid,hi,depth+1)
    return [x+y for x,y in zip(first,last)],n+m

def line(a,b,t):
    return [x+(y-x)*t for x,y in zip(a,b)]
def straight(a,b):
    return rays(lambda t:quantities(line(a,b,t)))
def stages(a):
    p,_,kicks=stage(a)
    x,n=straight(a,p)
    y,m=rays(lambda t:quantities([z*(I*t*r).exp() for z,r in zip(p,kicks)]))
    return [i+j for i,j in zip(x,y)],n+m
def nearest(states,angle):
    roots=[delta(a).sqrt() for a in states]
    assert all(abs(u)>0 for u in roots)
    # At equal centroid offsets the sign of the real inner product
    # determines the nearest pairing. Correct the final principal root
    # by the known common rotation to compare it with the first.
    dots=[(x.conjugate()*y).real for x,y in zip(roots,roots[1:])]
    dots.append((roots[-1].conjugate()*roots[0]*(I*angle).exp()).real)
    return sum(1-side(v) for v in dots)%2

def inspect(case):
    orb,ang,tr,q,b,bits=isolate(case)
    gauged=list(map(gauge,orb))
    for x,y in zip(gauged[0],gauged[-1]):
        assert (x-y).contains(0)
    def tally(seq):
        rows,n=zip(*seq)
        vals=list(map(sum,zip(*rows)))
        assert vals[2:]==[vals[0]+vals[1],vals[0]-vals[1]]
        return vals,sum(n)
    chord,n=tally(straight(x,y) for x,y in zip(gauged,gauged[1:]))
    staged,m=tally(stages(x) for x in orb[:-1])
    d=list(map(delta,gauged))
    direct=sum(rays(lambda t:[x+(y-x)*t])[0][0] for x,y in zip(d,d[1:]))
    raw=list(map(delta,orb))
    lab=sum(rays(lambda t:[x+(y-x)*t])[0][0] for x,y in zip(raw,raw[1:]))
    lab+=rays(lambda t:[raw[-1]*(-2*I*ang*t).exp()])[0][0]
    gauged_nearest=nearest(gauged,0)
    assert direct%2==gauged_nearest
    assert lab%2==nearest(orb,ang)
    levels = [sum(abs(v)**2 for v in state) for state in orb[:-1]]
    peaks = [max(abs(v).lower() for v in state) for state in orb[:-1]]
    floor=int(float(min(peaks)*1000))  # proposal only, checked below
    assert min(peaks)>R(floor)/1000 and floor>=5587 and all(q>60 for q in levels)
    return dict(period=len(orb)-1, alpha=ang.str(22), trace=tr.str(13),
                peak_lower_thousandths=floor,
                contraction=q.str(4), relative_residual=b.str(4),
                uniqueness_exponent=bits, intensities=[v.str(13) for v in levels],
                chamber_counts=[n,m], chord=chord, staged=staged,
                linear_delta=direct,host_nearest_swap=gauged_nearest,
                lab_linear_with_rotation=lab,lab_nearest_swap=nearest(orb,ang))

if __name__=="__main__":
    for case in load("native/seeds.json"):
        print(json.dumps(inspect(case)), flush=True)
