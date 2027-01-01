"""An entire one-sided launch interval, including its first visits.
A real 6D enclosure by sums of line segments controls wrapping.
The only non-interval operations choose centers and generator midpoints.
"""
from enclose import A,Z,ctx,aq,Q,prepare,seed,update,n2,coords,test
from flint import arb_mat as Mat

def realvec(xs):return [a for x in xs for a in (x.real,x.imag)]
def complexvec(v):return [Z(v[j],v[j+1]) for j in [0,2,4]]
def basis(j):return complexvec([int(i==j) for i in range(6)])
def ball(r):return A(0,abs(r).upper())

def jacobian(z,k,lam):
    # Derivative of the prestage and then of the three simultaneous rotations.
    f=[A(2)/5+(w-n2(x))/20 for w,x in zip(k,z)]
    p=[x*b+sum(z)/5 for x,b in zip(z,f)]
    assert all(n2(x)>0 for x in p)
    c=[(x/n2(x).sqrt())**3 for x in p]
    rel=[[y*x.conjugate() for y in c] for x in c]
    spins=[]
    for i,r in enumerate(rel):
        sine=sum(x.imag for j,x in enumerate(r) if i!=j)
        sn,cs=(lam*sine).sin_cos()
        spins.append(Z(cs,sn))
    columns=[]
    for a in range(6):
        dz=basis(a)
        dp=[b*d+sum(dz)/5-x*(x.conjugate()*d).real/10 for x,b,d in zip(z,f,dz)]
        phase=[(d/x).imag for d,x in zip(dp,p)]
        ds=[3*lam*sum(x.real*(phase[j]-phase[i]) for j,x in enumerate(r) if i!=j)
            for i,r in enumerate(rel)]
        columns.append(realvec([r*(d+Z(0,s)*y) for r,d,s,y in zip(spins,dp,ds,p)]))
    return Mat(columns).transpose()

def corridor(sign,exp,report=True):
    ctx.prec=1200
    u,v,w,trap,k,lam=prepare(ctx.prec)
    ctx.prec=160
    radius=A(2)**(-exp-1)
    t=A(sign*(1-radius),radius)
    assert t.contains(sign) and t.contains(sign*(1-2*radius))
    y=realvec(seed(t,1,True))
    x=[a.mid() for a in y]
    # Images of the old segments never have to be boxed individually.
    # Six fresh axis generators cover all local nonlinear and rounding errors.
    G=Mat(6,6*202)
    for j in range(6):G[j,j]=(y[j]-x[j]).abs_upper()
    hits=[None,None]
    expected=[198,199] if sign==1 else [166,165]
    for n in range(max(expected)+1):
        R=[sum(abs(G[i,j]) for j in range(6*(n+1))).upper() for i in range(6)]
        if any(not r<A('0.1') for r in R):raise ArithmeticError(('wide',n))
        box=complexvec([a+ball(r) for a,r in zip(x,R)])
        c=coords(box,u,v,w)
        for j,trial in enumerate([c,c[:3]+[-c[3],-c[4]]]):
            if hits[j] is not None:continue
            try:inside,_=test(trial,trap)
            except ArithmeticError:raise ArithmeticError(('boundary',n))
            if inside:hits[j]=n
        if None not in hits:break
        J=jacobian(box,k,lam)
        L=Mat([[J[i,j].mid() for j in range(6)] for i in range(6)])
        E=(J-L)*Mat([[ball(r)] for r in R])
        out=realvec(update(complexvec(x),k,lam))
        x=[a.mid() for a in out]
        G=L*G
        for j in range(6):G[j,6*(n+1)+j]=(E[j,0]+(out[j]-x[j])).abs_upper()
    assert hits==expected
    if report:print('Entire interval at sign',sign,'width 2^-'+str(exp),'U,H',hits,flush=True)
    return hits

def cutoff(exp,p):
    # 1/16 - q(1-r) > 1/16 - q(p), so t(p) lies strictly in the tested strip.
    t=1-Q(1,2**exp)
    q=3*(4+t*t)**2/(400*(2+t*t))
    assert Q(3,50)<q<Q(p-15,16*p+14)<Q(1,16)
    assert (1-16*q)>0
    print('Sufficient p >=',p)

if __name__=='__main__':
    corridor(1,25)
    cutoff(25,4_000_000_000)
    corridor(-1,23)
    cutoff(23,1_000_000_000)
