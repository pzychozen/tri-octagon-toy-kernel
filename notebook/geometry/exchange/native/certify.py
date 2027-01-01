"""Validate genuine relative periodic orbits of the fixed M3 map.
All decisions use Arb enclosures. The input doubles only suggest initial guesses.
"""
from pathlib import Path
import sys,json
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent))
from enclose import Z,A,ctx,prepare,update,n2
from corridor import Mat,jacobian,realvec,complexvec,basis
if not __debug__:raise RuntimeError('Assertions required')
ctx.prec=480
U,_,_,_,K,L=prepare(ctx.prec)
I=lambda n:Mat([[int(i==j) for j in range(n)] for i in range(n)])
def rot(t):
    s,c=t.sin_cos()
    return Z(c,s)
def stage(z):
    p=[x*(A(2)/5+(w-n2(x))/20)+sum(z)/5 for w,x in zip(K,z)]
    assert all(n2(v)>0 for v in p)
    c=[(v/n2(v).sqrt())**3 for v in p]
    k=[L*(c[j].conjugate()*(c[j-1]+c[(j+1)%3])).imag for j in range(3)]
    return p,k
def scale(z,r):return [x*r for x in z]
def add(x,y):return [a+b for a,b in zip(x,y)]
def rotation(r):return Mat([realvec(scale(basis(j),r)) for j in range(6)]).transpose()
def value(x,n):
    z=complexvec(x);tr=[z];J=I(6)
    for j in range(n):
        J=jacobian(z,K,L)*J
        z=update(z,K,L)
        tr.append(z)
    r=rot(x[-1])
    y=scale(tr[0],r)
    res=realvec(add(z,scale(y,-1)))+[x[1]]
    jac=J-rotation(r)
    last=realvec(scale(y,Z(0,-1)))
    B=Mat([[jac[i,j] for j in range(6)]+[last[i]] for i in range(6)]+[[0,1,0,0,0,0,0]])
    return Mat([[u] for u in res]),B,tr,rotation(r.conjugate())*J
def rownorm(B):return max(sum(abs(B[i,j]) for j in range(B.ncols())).upper() for i in range(B.nrows()))
def midpoint(B):return Mat([[B[i,j].mid() for j in range(B.ncols())] for i in range(B.nrows())])
def isolate(guess,n):
    x=[A(str(guess[i])) for i in [0,3,1,4,2,5,6]]
    for _ in range(5):
        r,B,_,_=value(x,n)
        change=B.solve(r)
        x=[(a-change[i,0]).mid() for i,a in enumerate(x)]
    rad=A(2)**-180
    X=[a+A(0,rad) for a in x]
    r,B,_,_=value(x,n)
    _,J,tr,D=value(X,n)
    C=midpoint(B.inv())
    # On the closed cube x + [-rad,rad]^7, T(w)=w-CG(w)
    # is a contraction mapping strictly inside itself. C is invertible
    # because C*DG is invertible by the same row bound.
    b=rownorm(C*r)
    q=rownorm(I(7)-C*J)
    assert q<1 and b+rad*q<rad and X[0]>0
    assert q<A(2)**-100 and b<A(2)**-300
    assert all(abs(y)>0 for y in tr[0])
    # No smaller positive return modulo common phase.
    assert all(any(abs(a)-abs(b)>0 or abs(a)-abs(b)<0 for a,b in zip(tr[0],z)) for z in tr[1:-1])
    alpha=X[-1]
    assert abs(alpha)>0 and abs(alpha)<A.pi()
    trace=sum(D[j,j] for j in range(6))
    assert abs(trace)>6
    print('Period',n,'alpha',alpha.str(19),'trace of co-rotating derivative',trace.str(10))
    print('contraction q < 2^-100, centered residual after preconditioning < 2^-300')
    return tr,alpha,trace

W=Z(-1,A(3).sqrt())/2
def modes(z):
    return [(z[0]+W*z[1]+W.conjugate()*z[2])/3,
            (z[0]+W.conjugate()*z[1]+W*z[2])/3,
            sum(x*u for x,u in zip(z,U))]
def gauged(z):
    a=modes(z)[2]
    assert abs(a)>0
    return scale(z,a.conjugate()/abs(a))
def delta(z):
    t=sum(z)/3
    return -sum((a-t)**2 for a in z)/3
def inc(a,b):
    assert abs(a)>0 and abs(b)>0
    prod=a.conjugate()*b
    assert prod.real>0 or abs(prod.imag)>0
    return prod.arg()
def clearance(a,b):
    # Distance to 0 along the segment from a to b. The line distance
    # works for any noncollinear endpoints; positive dot also gives a bound.
    x=a.conjugate()*b
    if x.real>0:return (min(abs(a).lower(),abs(b).lower())/2).lower()
    return (abs(x.imag)/abs(a-b)).lower()
def segments(first,last):
    h=[clearance(a,b) for a,b in zip(first,last)]
    assert all(a>0 for a in h)
    return [inc(a,b) for a,b in zip(first,last)],h
def kick(p,k,top=15):
    def at(s):return modes([x*rot(s*t) for x,t in zip(p,k)])
    def split(a,b,depth):
        m=at(a.union(b))
        y=at(a)
        # Entire subarc in the open half-plane about its first point.
        if all((u.conjugate()*v).real>abs(u)*A('0.00001') for u,v in zip(y,m)):
            return [inc(u,v) for u,v in zip(y,at(b))],[((u.conjugate()*v).real/abs(u)).lower() for u,v in zip(y,m)],1
        assert depth>0
        c=(a+b)/2
        l,s,n=split(a,c,depth-1);r,t,o=split(c,b,depth-1)
        return add(l,r),[min(i,j) for i,j in zip(s,t)],n+o
    return split(A(0),A(1),top)
def integer(a):
    turns=a/(2*A.pi())
    n=round(float(turns))
    assert abs(turns-n)<A(2)**-75
    return n
def check(tr,alpha):
    # A and B denote complex Fourier coordinates. delta = -2 A B.
    # Their difference in argument is gauge independent. Subtracting
    # twice the host argument gives the actual delta winding in that chart.
    g=[gauged(z) for z in tr]
    turns=[];straight=[A(0)]*3;stages=list(straight);near=A(0)
    raw=A(0)
    segbound=[];ampbound=[];kickbound=[];boxes=0
    for i,z in enumerate(tr[:-1]):
        a,b=map(modes,[g[i],g[i+1]])
        inc1,h=segments(a,b)
        straight=add(straight,inc1);segbound.extend(h)
        p,k=stage(z)
        inc2,h=segments(modes(z),modes(p));ampbound.extend(h)
        inc3,h,j=kick(p,k);kickbound.extend(h);boxes+=j
        stages=add(stages,add(inc2,inc3))
        near+=inc(delta(g[i]),delta(g[i+1]))
        raw+=inc(delta(z),delta(tr[i+1]))
        turns.append([float(u) for u in inc1+inc2+inc3])
    def winds(total):
        a,b,c=total
        q=integer(a-c);r=integer(b-c)
        assert integer(a+b-2*c)==q+r and integer(a-b)==q-r
        return dict(first=q,second=r,discriminant=q+r,shape=q-r)
    assert abs(sum(x*u for x,u in zip(tr[0],U)))>0
    bounds=[min(l) for l in (segbound,ampbound,kickbound)]
    print('least linear/amp/kick', list(map(float,bounds)))
    assert all(x>A(1)/10**12 for x in bounds)
    desc=dict(chord=winds(straight),staged=winds(stages),nearest=integer(near),
              lab_nearest_after_align=integer(raw-2*alpha),
              kick_boxes=boxes,clearance=[float(x) for x in bounds])
    print(desc)
    desc['increments']=turns
    return desc
def pack(z):return [[float(x.real),float(x.imag)] for x in z]
def run():
    out=[]
    for case in json.loads((P/'seeds.json').read_text()):
        n=case['period']
        tr,a,trace=isolate(case['guess'],n)
        result=check(tr,a)
        stages=[stage(z) for z in tr[:-1]]
        out.append(dict(period=n,angle=float(a),trace=float(trace),intensity=float(sum(map(n2,tr[0]))),
                        states=[pack(z) for z in tr],pre=[pack(p) for p,k in stages],
                        kicks=[list(map(float,k)) for p,k in stages],**result))
    assert out[0]['chord']['discriminant']%2==1 and out[0]['staged']['discriminant']%2==1
    assert out[1]['chord']['discriminant']%2==0 and out[1]['staged']['discriminant']%2==1
    assert out[2]['chord']['discriminant']%2==1 and out[2]['staged']['discriminant']%2==1
    (P/'cycles.json').write_text(json.dumps(dict(host=[float(x) for x in U],cases=out),indent=1)+'\n')
if __name__=='__main__':run()
