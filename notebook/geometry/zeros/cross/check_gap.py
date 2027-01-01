"""Direct side tests on the public orbit enclosures. Run with assertions on."""
from quarter import isolate,load,stage,chord,kick,gauge,modes
from verify_cross import R,C,delta,rays
from pathlib import Path
import csv
if not __debug__: raise RuntimeError('Assertions are required')
def sign(q):
    assert abs(q)>0
    return 1 if q>0 else -1
def G(z):
    return [sum(z)-3*x for x in z]
def geom(z,v):
    d=[z[(j+1)%3]-z[(j+2)%3] for j in range(3)]
    e=[v[(j+1)%3]-v[(j+2)%3] for j in range(3)]
    return G([x.real*x.real+x.imag*x.imag for x in d]),G([2*(x.conjugate()*y).real for x,y in zip(d,e)])
def chart(g):
    return C(g[0],(g[2]-g[1])/R(3).sqrt())
def projection(z):
    return [chart(geom(z,z)[0])]
def check(z):
    g=geom(z,z)[0]
    q=delta(z)
    gap4=16*(q.real*q.real+q.imag*q.imag)
    assert (243*gap4-32*sum(x*x for x in g)).contains(0)
    assert gap4>0
def roots(path,k,avg):
    def evalat(t):
        v,d=geom(*path(t))
        def f(g):
            x=g[k]
            y=g[(k+2)%3]-g[(k+1)%3]
            return (x,y) if avg else (y,x)
        return f(v),f(d)[0]
    def search(i,n):
        assert n<55
        a=R(i)/2**n
        b=R(i+1)/2**n
        (v,c),d=evalat(a.union(b))
        if abs(v)>0: return []
        if abs(d)>0 and abs(c)>0:
            p=sign(evalat(a)[0][0])
            q=sign(evalat(b)[0][0])
            if p==q: return []
            if n>=34:
                assert n==34 and sign(d)==q
                check(path(a.union(b))[0])
                return [(i,n,sign(c),sign(d),('avg' if avg else 'eq')+str(k))]
        return search(2*i,n+1)+search(2*i+1,n+1)
    return search(0,0)
def det(a,b):return (a.conjugate()*b).imag
def threshold(z):
    p,_,_=stage(z)
    step=[y-x for x,y in zip(z,p)]
    a=modes(z)[0]
    B=modes(step)[0]
    e=modes([step[0],C(0),C(0)])[0]
    t=-det(a,e)/det(B,e)
    skew=det(B,a)/det(B,e)
    merged=[x+(t-skew if j==0 else t)*y for j,(x,y) in enumerate(zip(z,step))]
    assert all(x.contains(0) for x in geom(merged,merged)[0])
    assert all(abs(merged[j]-merged[j-1])>0 for j in range(3))
    assert abs(skew-R('0.0366088723633972969044'))<R('1e-21')
    assert t>R(1)/18 and t<R(4)/9
    print('3B update 2, site A lag, simultaneous zero of the three contrasts')
    print('progress',t.str(21),'spread',skew.str(21),'squared side', (abs(merged[0]-merged[1])**2).str(15))
    dt=geom(merged,step)[1]
    dd=geom(merged,[-step[0],C(0),C(0)])[1]
    jac=det(chart(dt),chart(dd))
    print('det d(X,Y)/d(t,d)',jac.str(14))
    assert abs(jac)>0
    slopes=[]
    for j in range(3):
        for kind in ('mean','eq'):
            def f(g):
                return g[j] if kind=='mean' else g[(j+2)%3]-g[(j+1)%3]
            assert abs(f(dt))>0
            slopes.append((-f(dd)/f(dt),kind+'ABC'[j]))
    slopes.sort(key=lambda row:float(row[0]))
    assert all(l[0]<r[0] for l,r in zip(slopes,slopes[1:]))
    print('dt/dd',[(k,s.str(11)) for s,k in slopes])
    assert [k for s,k in slopes]==['eqC','meanB','eqA','meanC','eqB','meanA']
def delayed(orb,d):
    # Integrate winding of the projected G vector using half-plane bounds.
    # W is piecewise cubic, so split at each change of formula.
    total=0
    for i,x in enumerate(orb[:-1]):
        p,_,k=stage(x)
        for l,h,m in [(0,1,0),(1,8,1),(8,9,2),(9,10,3),(10,17,4),(17,18,5)]:
            def curve(u):
                t=(l+(h-l)*u)/18
                S=lambda v:v*v*(3-2*v)
                W=[S(18*t),R(1),S(9-18*t),-S(18*t-9),R(-1),-S(18-18*t)][m]
                return projection([a+(t-d*W if j==0 else t)*(b-a) for j,(a,b) in enumerate(zip(x,p))])
            total+=rays(curve)[0][0]
        total+=rays(lambda t:projection(kick(p,k)(t)[0]))[0][0]
    return total
with (Path(__file__).resolve().parents[1]/'side_events.csv').open(newline='') as f:
    expected=[tuple(r.values()) for r in csv.DictReader(f)]
got=[]
for name,seed in zip(['3A','3B','4'],load('native/seeds.json')):
    orb,*_=isolate(seed)
    for kind in ['chord','stages']:
        winding=0
        count=0
        bytick=[]
        for tick,z in enumerate(orb[:-1]):
            p,_,k=stage(z)
            pieces=[('amplitude',chord(z,p)),('kick',kick(p,k))] if kind=='stages' else [('chord',chord(gauge(z),gauge(orb[tick+1])))]
            tickrows=[]
            for part,path in pieces:
                winding+=rays(lambda t:projection(path(t)[0]))[0][0]
                for j in range(3):
                    for avg in [True,False]:
                        for row in roots(path,j,avg):
                            got.append(tuple(map(str,(name,kind,tick,part,*row))))
                            tickrows.append((row[2],row[4]))
            bytick.append(len(tickrows))
            if name=='3B' and kind=='stages':assert len(set(tickrows))==len(tickrows)==12
            count+=len(tickrows)
        print(name,kind,'winding',winding,'events',count,'by tick',bytick)
    if name=='3B':
        threshold(orb[1])
        for m,want in [(36,-3),(37,-2)]:
            v=delayed(orb,R(m)/1000)
            assert v==want
            print('spread',str(m)+'/1000','G winding',v)
assert sorted(got)==sorted(expected) and len(got)==194
print('Matched all 194 event brackets, companion and derivative signs.')
