"""Directed checks of 3B clock skew, from the M3 parameter receipts.

Root isolation, branch checks, stage values and signed ray counts are reused
read-only. No trajectory, gauge, well, kick or prestage is fitted here.
"""
import sys
from pathlib import Path
base = Path(__file__).resolve().parents[1] / "source"
sys.path.insert(0, str(base.parent / "deps"))
sys.path.insert(0, str(base / "cross"))
from verify_cross import R,C,I,load,isolate,anchor,stage,quantities,rays,arb,k

if not __debug__:
    raise RuntimeError("Assertions required")
case = load("native/seeds.json")[1]
assert case["period"] == 3 and k[0] < k[1] < k[2]
orbit,angle,*_ = isolate(case)
edges = []
for z in orbit[:-1]:
    p,_,kick = stage(z)
    edges.append((z,p,kick))

def det(u,v):
    return (u.conjugate()*v).imag

def modes(z):
    a = z[0]-(z[1]+z[2])/2
    b = I*R(3).sqrt()*(z[1]-z[2])/2
    return (a+b)/3, (a-b)/3, anchor(z)

def data(z,p):
    shift=[b-a for a,b in zip(z,p)]
    # No point of any individual straight site path is zero.
    assert all(abs(det(a,b))>0 for a,b in zip(z,p))
    site=[modes([v if i==j else C(0) for i,v in enumerate(shift)])
          for j in range(3)]
    return zip(modes(z),modes(shift),zip(*site))

def singularities():
    print("3B phase",angle.str(17))
    print("tick mode determinant weights, lower bound on skew, extremal lagger and clocks")
    all_bounds={}
    for j,(z,p,_) in enumerate(edges):
        for mode,(a,b,site) in zip("ABH",data(z,p)):
            ell=[det(b,d) for d in site]
            assert all(abs(q)>0 for q in ell)
            capacity=sum(q for q in ell if q>0)
            lower=abs(det(a,b))/capacity
            assert lower>0
            all_bounds[j,mode]=lower
            print(j,mode,*(q.str(9) for q in ell),"bound",lower.str(19))
            if (j,mode)==(1,"A"):
                assert ell[0]>0 and ell[1]<0 and ell[2]<0 and det(a,b)<0
                # With τ=(t−d,t,t) solve a+b*t−d*site[0]=0.
                t=-det(a,site[0])/ell[0]
                d=-det(a,b)/ell[0]
                assert R(1)/18<t<R(4)/9 and 0<t-d<t<1
                assert arb("0.0366088723633972")<d<arb("0.0366088723633974")
                assert (a+b*t-d*site[0]).contains(0)
                print("critical t",t.str(21),"lagged t", (t-d).str(21),"skew",d.str(21))
    assert all(d>arb("0.038") for idx,d in all_bounds.items() if idx!=(1,"A"))
    print("All eight other obstruction bounds > 0.038")

def line(z,p,t):
    return [x+(y-x)*u for x,y,u in zip(z,p,t)]

def smooth(u):
    return u*u*(3-2*u)

# The six polynomial pieces of W(t) in Paths.md, in eighteenths.
pieces=[(0,1,lambda t:smooth(18*t)),
        (1,8,lambda t:R(1)),
        (8,9,lambda t:smooth(9-18*t)),
        (9,10,lambda t:-smooth(18*t-9)),
        (10,17,lambda t:R(-1)),
        (17,18,lambda t:-smooth(18-18*t))]

def delay(d):
    def make(z,p):
        for left,right,W in pieces:
            yield R(left)/18,R(right)/18,lambda t,w=W:line(z,p,[t-d*w(t),t,t])
    return make

def polar(logarithmic):
    def make(z,p):
        def interpolate(t):
            def one(a,b):
                if logarithmic:
                    return a*(t*(b/a).log()).exp()
                theta=(a.conjugate()*b).arg()
                return ((1-t)*abs(a)+t*abs(b))*a/abs(a)*(I*t*theta).exp()
            return [one(a,b) for a,b in zip(z,p)]
        return [(R(0),R(1),interpolate)]
    return make

def rank_clocks(z,p):
    # A second non-exchanging comparison, with exactly mean progress t.
    return [(R(0),R(1),lambda t:line(z,p,[t*t,t,2*t-t*t]))]

def distinct(d):
    """All three pair differences avoid zero on each piece.
    This also works with an interval for d, independently of whether
    a harmonic mode vanishes in its interior.
    """
    def pairs(z):
        return [z[0]-z[1],z[1]-z[2],z[2]-z[0]]
    def cover(path,l,r,depth=0):
        assert depth<40
        if all(abs(x)>0 for x in pairs(path(l.union(r)))):
            return 1
        m=(l+r)/2
        return cover(path,l,m,depth+1)+cover(path,m,r,depth+1)
    panels=0
    for z,p,kicks in edges:
        for l,r,path in delay(d)(z,p):
            panels+=cover(path,l,r)
        panels+=cover(lambda t:[x*(I*t*r).exp() for x,r in zip(p,kicks)],R(0),R(1))
    print("Pairwise distinct sites on",float(d.lower()),"through",float(d.upper()),
          "using",panels,"interval cells")

def through(make,label,expected):
    counts=[0]*4
    panels=0
    for z,p,kicks in edges:
        paths=list(make(z,p))
        paths.append((R(0),R(1),lambda t:[x*(I*t*r).exp() for x,r in zip(p,kicks)]))
        for l,r,path in paths:
            row,n=rays(lambda t:quantities(path(t)),l,r)
            counts=[a+b for a,b in zip(counts,row)]
            panels+=n
    assert counts[2]==counts[0]+counts[1] and counts[3]==counts[0]-counts[1]
    print(label,counts,"half-plane cells",panels,flush=True)
    assert counts==expected

if __name__=="__main__":
    singularities()
    print("turns of host-aligned A, B, discriminant, shape")
    through(delay(R(0)),"simultaneous",[0,3,3,-3])
    through(delay(R(36)/1000),"C1 delay 36/1000",[0,3,3,-3])
    through(delay(R(37)/1000),"C1 delay 37/1000",[1,3,4,-2])
    distinct(R(0))
    distinct((R(36)/1000).union(R(37)/1000))
    through(polar(False),"polar linear",[0,3,3,-3])
    through(polar(True),"polar geometric",[0,3,3,-3])
    through(rank_clocks,"well rank t^2,t,2t-t^2",[3,3,6,0])
