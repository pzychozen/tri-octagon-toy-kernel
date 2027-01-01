"""Independent signed-axis check. Run in this directory. Needs python-flint and mpmath."""
import csv, json, sys, os, math
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp
sys.path.insert(0,str(Path(__file__).resolve().parent/'deps'))
from flint import arb as A, acb as Z, ctx
if not __debug__: raise RuntimeError("Assertions are required")
P=Path(__file__).resolve().parent
cert=json.loads((P/'premises/m2_accepted_certificate.json').read_text())['integer_interval_certificate']
rec=json.loads((P/'premises/m3_accepted_support.json').read_text())['values']['exact_receipts']
w=['1','1.2208964704604097','6.35310346037241']
def aq(q):
    r=Q(q)
    return A(r.numerator)/r.denominator
def n2(z):
    return z.real*z.real+z.imag*z.imag
def inner(a,b):
    return sum(x*y for x,y in zip(a,b))

@lru_cache(None)
def prepare(bits):
    # mpmath only proposes a box. Acceptance uses directed arithmetic.
    mp.prec=bits+130
    wells=list(map(A,w))
    x=mp.findroot(lambda *a:[a[i]*(mp.mpf(w[i])-a[i]*a[i])+4*(sum(a)-3*a[i]) for i in range(3)],(1.55,1.57,2.09))
    S=2**(bits-48)
    m=[int(xx*S) for xx in x]
    low=[A(v-16)/S for v in m]
    high=[A(v+16)/S for v in m]
    u=[a.union(b) for a,b in zip(low,high)]
    for i,b in enumerate(cert['host_box']):
        den=2**int(b['denominator_power_of_two'])
        assert A(int(b['lo_numerator']))/den<u[i]<A(int(b['hi_numerator']))/den
        diag=A(3)/5+(wells[i]-3*u[i]**2)/20
        assert 0<diag and diag+A(2)/5<1
        def residual(y):return y[i]*(wells[i]-y[i]*y[i])+4*(sum(y)-3*y[i])
        assert residual(low)>0 and residual(high)<0
    # This monotone contraction maps its box into itself. By M2 uniqueness
    # its fixed point is the selected host. M u=u, hence its other eigenvalues
    # have sum trace(M)-1 and squared difference 2(trace(M^2)-1)-(trace(M)-1)^2.
    diag=[A(3)/5+(ww-a*a)/20 for ww,a in zip(wells,u)]
    T=sum(diag)-1
    L=(T+(2*(sum(d*d for d in diag)+A(6)/25-1)-T*T).sqrt())/2
    strength=(1+1/L)/9+A(1)/200
    assert aq(rec['lambda_parameter'][0]) < strength < aq(rec['lambda_parameter'][1])
    x0,x1,x2=u
    a=(x0*x0+x1*x1).sqrt()
    b=(a*a+x2*x2).sqrt()
    v=[x1/a,-x0/a,A(0)]
    z=[x0*x2/a/b,x1*x2/a/b,-a/b]
    trap=[tuple(map(aq,d)) for d in rec['Up']]
    assert all(aq(a)<=-hi and aq(b)>=-lo if j>2 else aq(a)==lo and aq(b)==hi
               for j,((a,b),(lo,hi)) in enumerate(zip(rec['HUp'],trap)))
    return u,v,z,trap,wells,strength

def seed(t,branch,matched):
    x=[Z(1),Z(-1,-A(3).sqrt())/2,Z(-1,A(3).sqrt())/2]
    d=(t if isinstance(t,A) else aq(t))/2
    return [(y+x[branch]*d)/((1+d*d).sqrt() if matched else 1) for y in x]

def update(z,k,lam):
    # Cubes of normalized prestages. No angle subtraction or branch cut.
    a=sum(z)/5
    p=[x*(A(2)/5+(w-n2(x))/20)+a for w,x in zip(k,z)]
    lengths=[n2(x).sqrt() for x in p]
    if not all(r>0 for r in lengths):raise ArithmeticError('prestage')
    cube=[(x/r)**3 for x,r in zip(p,lengths)]
    out=[]
    for j,x in enumerate(p):
        kick=lam*(cube[j].conjugate()*(cube[j-1]+cube[(j+1)%3])).imag
        sn,cs=kick.sin_cos()
        out.append(x*Z(cs,sn))
    return out
def coords(x,u,v,z):
    anchor=inner(u,x)
    if not n2(anchor)>0:raise ArithmeticError('anchor')
    rot=anchor.conjugate()/n2(anchor).sqrt()
    gauged=[t*rot for t in x]
    b=[q.imag for q in gauged]
    return [q.real-r for q,r in zip(gauged,u)]+[inner(v,b),inner(z,b)]
def score(x):return (1-n2(sum(z*z for z in x))/sum(map(n2,x))**2)/12
def test(q,trap):
    diffs=[bound for t,(a,b) in zip(q,trap) for bound in (t-a,b-t)]
    if any(y<0 for y in diffs):
        return False,max(-float(y.upper()) for y in diffs if y<0)
    if all(y>0 for y in diffs):
        return True,min(float(y.lower()) for y in diffs)
    raise ArithmeticError("indeterminate membership")
def one(case):
    t,channel,matched=case
    for bits in [1200,2200,3600]:
        ctx.prec=bits
        u,v,z,trap,k,lam=prepare(bits)
        x=seed(t,channel,matched)
        margins=[1e3,1e3]
        hits=[None,None]
        interior=[None,None]
        try:
            for n in range(550):
                if n==1: m=float(score(x))
                c=coords(x,u,v,z)
                for j,trial in enumerate([c,c[:3]+[-c[3],-c[4]]]):
                    if hits[j] is not None:continue
                    inside,margin=test(trial,trap)
                    if inside:
                        hits[j]=n
                        interior[j]=margin
                    else:margins[j]=min(margins[j],margin)
                if None not in hits:
                    assert (hits[0]-hits[1])%2==1
                    return [str(t),channel,int(matched),bits,*hits,*margins,*interior,m]
                x=update(x,k,lam)
        except ArithmeticError: continue
    raise ValueError(case)
def go():
    cases=[(Q(j,256),1,flag) for flag in (True,False) for j in range(-256,257)]
    cases.extend((Q(t),axis,True) for axis in (0,2) for t in ('1','-1','1/2','-1/2'))
    with ProcessPoolExecutor(6) as pool, (P/'visits.csv').open('w',newline='') as f:
        cw=csv.writer(f);cw.writerow('t opposite matched bits U H_U prior_U prior_H interior_U interior_H M1'.split())
        for n,r in enumerate(pool.map(one,cases,chunksize=8),1):
            cw.writerow(r)
            if n%80==0:print(n,flush=True);f.flush()
    rows=list(csv.DictReader((P/'visits.csv').open()))
    lookup={(Q(r['t']),int(r['matched'])):int(r['U']) for r in rows if r['opposite']=='1'}
    assert len(lookup)==1026
    for which in ('axis','mirror','axis_raw','mirror_raw'):
        file=P/'source'/(which+'.csv')
        if not file.exists():continue
        for r in csv.DictReader(file.open()):
            key=(Q(int(r['numerator']),int(r['denominator'])),int('raw' not in which))
            assert lookup[key]==int(r['first_U_plus']),key
        print(which,'matched')
if __name__=='__main__':
    if '--all' in sys.argv:go()
    else:
        for case in [(Q(i),j,True) for i,j in [(0,1),(1,1),(-1,1),(1,0),(1,2)]]:
            print(one(case))
