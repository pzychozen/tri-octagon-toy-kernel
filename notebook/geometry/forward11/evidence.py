"""Supplement to the exact calculations. Pure Python, no model or external files."""
from math import sin, cos, pi, sqrt, degrees
from cmath import phase, rect
from fractions import Fraction as F
import hashlib, pathlib
assert __debug__

print("Forward11.lean SHA-256",hashlib.sha256(pathlib.Path(__file__).with_name("Forward11.lean").read_bytes()).hexdigest())
for w in (1,7):
    targets=(1,11,0)
    print("Twelfths per time unit",w)
    print("First continuous +30, -30, relative return",
          *(str(F(q or 12,w)) for q in targets))
    print("First sampled +30, -30, relative return",
          *(next(n for n in range(1,13) if w*n%12==q) for q in targets))

eps=1/20
g=1/5
k=(1.,1.2208964704604097,6.35310346037241)
l=.36747639460421353655+1/200 # only a numerical approximation to Paper G's strength
def pre(x):
    return [a+eps*a*(k[i]-abs(a)**2)+g*(x[i-1]+x[(i+1)%3]-2*a) for i,a in enumerate(x)]
def kicks(v):
    p=list(map(phase,v))
    return [l*sum(sin(3*(b-a)) for b in p) for a in p]
def invert(v):
    x=[0j]*3
    for _ in range(80):
        x=[(a-g*(x[i-1]+x[(i+1)%3])+eps*abs(x[i])**2*x[i])/(1-2*g+eps*k[i]) for i,a in enumerate(v)]
    return x

peak=0.
bounds=[10.,-10.]
count=0
for n in range(1,12,2):
    for c in range(360):
        responses=[]
        for spin in (+1,-1):
            targets=[rect(.2,a*pi/180) for a in (120*n,spin*90*n,c)]
            x=invert(targets)
            v=pre(x)
            peak=max(peak,max(abs(a-b) for a,b in zip(targets,v)))
            a,b,_=kicks(v)
            responses.append(b-a)
            sign=(1 if n%4==1 else -1)*spin
            s=sign*(b-a)/l
            assert s>=2-sqrt(2)-1e-11
            bounds=[min(bounds[0],s),max(bounds[1],s)]
            count+=1
        assert responses[0]*responses[1]<0
assert peak<1e-13
print("Prepared trials",count,"largest prestage error",format(peak,'.3g'))
print("Aligned response divided by lambda",*[format(e,'.12g') for e in bounds])

x=[1.,complex(-.5,-sqrt(3)/2),complex(-.5,sqrt(3)/2)]
old=[]
for n in range(404):
    v=pre(x)
    delta=kicks(v)
    if n==0:assert max(map(abs,delta))<1e-13
    old.append(x)
    if n in (0,1,2,401):
        print("M3 prestage",n,"kicks rad",*[format(t if abs(t)>1e-14 else 0,'.10g') for t in delta])
    x=[a*rect(1,t) for a,t in zip(v,delta)]
print("Consecutive / two-step max gaps after 401",*[format(max(abs(a-b) for a,b in zip(old[401],old[401+i])),'.5g') for i in (1,2)])
