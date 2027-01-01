"""Rational cross-checks for the addendum. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import isqrt
if not __debug__:
    raise ValueError("Assertions required")

def v3(x):
    assert x > 0
    n = 0
    while x % 3 == 0:
        n += 1
        x //= 3
    return n

def pairs(m,h):
    return [(a,h*h//a) for a in range(2,h*h)
            if h*h%a==0 and (a-1)%m==0 and (h*h//a-1)%m==0]

# By swap parity, any earlier triple has integer h. A triple at 33 forces m | 32.
starts=pairs(8,33)
mods=[m for m in range(1,33) if 32%m==0]
first={m:next((h for h in range(1,34) if len(pairs(m,h))==3),None) for m in mods}
assert first=={1:4,2:9,4:21,8:33,16:None,32:None}
print("first through 33",first)
assert starts==[(9,121),(33,33),(121,9)]
for a,b in starts:
    d=v3(a)-v3(b)
    j=(d+1)%3-1
    w=36+3*j
    assert (w+1)%9==pow(4,d,9)
    print((a,b),d,j,w,(w+1)%9,F(j,6))
for k,n in product(range(3,30),range(5)):
    K=k**(n+1)
    for j,l in product(range(k),repeat=2):
        assert ((1+K*j)*(1+K*l)-1-K*(j+l))%(k*K)==0
    assert len({(1+j*K)%(k*K) for j in range(k)})==k

# 24 full-turn sectors. Each grid's sum cancels in complete cycles,
# certified by multiplicities of all residues of a uniform cyclic subgroup.
for theta in (-4,0,4):
    for m in (8,12):
        for s in range(1,9):
            counts=Counter((theta*s+j*(24//m)*s)%24 for j in range(m))
            assert len(set(counts.values()))==1
            assert (len(counts)==1)==(s%m==0)
assert [x*8%24 for x in (-4,0,4)]==[16,0,8]
# The imaginary coordinate is represented in units of sqrt(3).
for a,b in product(range(33),repeat=2):
    if a+b>32:continue
    l,m,r=F(a,32),F(b,32),F(32-a-b,32)
    x=m-(l+r)/2
    y=(r-l)/2
    assert ((1-m)/2-y,(1+2*x)/3,(1-m)/2+y)==(l,m,r)
    assert (x*x+3*y*y==1)==(max(l,m,r)==1)
    assert (x==y==0)==(l==m==r)
for N in range(1,30):
    w=9**(N-1)
    rows=starts
    f=lambda t: 9*t+8*(t>=121*w)
    for _ in range(N):
        assert len({a*b for a,b in rows})==1
        rows=[(f(a),f(b)) for a,b in rows]
    assert [a*b-(297*w)**2 for a,b in rows]==[648*w,0,648*w]
for v,c,lam in product((F(1,2),F(1),F(10)),(0,1,5),(0,F(1,1000),2)):
    out=[]
    for a,b in starts:
        x=y=0
        for u in (v,0,0,0): x,y=u+b*y,a*x+c*y+lam*y*y
        assert x==1089*(c*v+lam*a*v*v)
        out.append(x)
    assert len(set(out))==(1 if lam==0 else 3)
print("PASS: lifted shifts, phase sectors, 561 mixtures, 29 delays, 27 pulse settings.")
