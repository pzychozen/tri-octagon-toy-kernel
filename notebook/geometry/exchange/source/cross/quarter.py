"""Opposite-ray tests for the three certified returns. No sampled root finder."""
from verify_cross import R, I, load, isolate, gauge, stage

if not __debug__:
    raise RuntimeError("Assertions are required")

def modes(z):
    x = z[0] - (z[1]+z[2])/2
    y = I*(z[1]-z[2])*R(3).sqrt()/2
    return (x+y)/3, (x-y)/3

def chord(p,q):
    d = [y-x for x,y in zip(p,q)]
    return lambda t: ([x+t*v for x,v in zip(p,d)],d)

def kick(p,k):
    def path(t):
        z = [u*(I*t*r).exp() for u,r in zip(p,k)]
        return z,[I*r*u for r,u in zip(k,z)]
    return path

def crossings(path,ref):
    # Y = a conj(b) conj(a0) b0 = normalized shape ratio times |b a0|^2.
    def evaluate(t):
        z,v = path(t)
        a,b = modes(z)
        da,db = modes(v)
        return a*b.conjugate()*ref, (da*b.conjugate()+a*db.conjugate())*ref
    def visit(j,n):
        assert n<=52
        left,right = R(j)/2**n,R(j+1)/2**n
        box,der = evaluate(left.union(right))
        if box.real>0 or abs(box.imag)>0:
            return []
        if box.real<0 and abs(der.imag)>0:
            y0,y1 = evaluate(left)[0].imag,evaluate(right)[0].imag
            assert abs(y0)>0 and abs(y1)>0
            if (y0>0)==(y1>0):
                return []
            if n>=26:
                assert (der.imag>0)==(y1>0)
                turn = -1 if y1>0 else 1
                return [(j,n,turn,box.real,y0,y1,der.imag)]
        return visit(2*j,n+1)+visit(2*j+1,n+1)
    return visit(0,0)

def verify(case,label,expected):
    orbit,*_ = isolate(case)
    a0,b0 = modes(orbit[0])
    ref = a0.conjugate()*b0
    assert abs(ref)>0
    stages = [stage(z) for z in orbit[:-1]]
    print(label)
    for kind,points in [("ticks",orbit),("prestages",[p for p,_,_ in stages])]:
        vals=[]
        for z in points:
            a,b=modes(z)
            assert abs(b)>0
            v=(a*b0)/(b*a0)
            assert v.real>R(3837)/10000
            vals.append(v.real.str(8))
        print("  Re normalized ratio",kind,*vals)
    counts=[0,0]
    for j,(p,_,k) in enumerate(stages):
        x,y=orbit[j:j+2]
        pieces=[("chord",chord(gauge(x),gauge(y))),
                ("amplitude",chord(x,p)),("kick",kick(p,k))]
        for kind,path in pieces:
            for m,n,turn,xbox,yl,yr,dy in crossings(path,ref):
                assert turn==-1 and n==26
                print(f"  {kind} tick {j} [{m},{m+1}]/2^{n}  turn {turn:+d}",
                      "Re(Y)", xbox.str(6), "Im(Y) ends", yl.str(5), yr.str(5),
                      "Im(Y')",dy.str(6))
                counts[int(kind!="chord")]+=turn
    assert counts==expected
    print("  signed crossings, chord and staged",counts)

if __name__=="__main__":
    cases=load("native/seeds.json")
    assert [c["period"] for c in cases]==[3,3,4]
    for case,label,expected in zip(cases,["3A","3B","4"],[[-1,-1],[0,-3],[-1,-1]]):
        verify(case,label,expected)
