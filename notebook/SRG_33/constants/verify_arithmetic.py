"""Generate the tables and run independent checks. Python >=3.10 plus mpmath."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from collections import Counter
import csv, sys, mpmath as mp

ROOT = Path(__file__).resolve().parent
mp.mp.dps = 60

def table(filename, fields, rows):
    with (ROOT / filename).open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(fields.split())
        writer.writerows(rows)

def hilbert(y, m):
    """Return residue, membership, unit, atom, classification and first witness."""
    if not (isinstance(m,int) and isinstance(y,int) and m>0 and y>=1):
        raise ValueError("positive integers required")
    r = y % m
    if (y-1) % m:
        return (r,False,False,"NA","outside","","")
    if y==1:
        return (r,True,True,False,"unit","","")
    for a in range(1+m,isqrt(y)+1,m):
        b, rem = divmod(y,a)
        if not rem and (b-1)%m==0:
            return (r,True,False,False,"reducible",a,b)
    return (r,True,False,True,"atom","","")

def shift(k,n,x):
    if not all(isinstance(i,int) for i in (k,n,x)) or k<=2 or n<0 or x<0:
        raise ValueError("integer k>2,n>=0,x>=0 required")
    K=k**(n+1)
    y=x+1
    status=hilbert(y,K)
    assert status[1]==(x%K==0)
    return (k,n,K,x,y,*status)

def count_tests():
    rowsA=[(m,y,*hilbert(y,m)) for m in (1,2,3,4,5,6,7,8,9,16,24,27,32,33)
           for y in [*range(1,1101),3993,105**2,15625,10**6,33**4]]
    fields="residue member unit atom status divisor cofactor"
    table("A_candidates.csv","m y "+fields,rowsA)
    rowsB=[shift(k,n,x) for k in (3,4,5,6,7,8,9,16,32) for n in range(4) for x in range(290)]
    table("B_shift.csv","k n K x shifted "+fields,rowsB)
    print("A",len(rowsA),Counter(a[-3] for a in rowsA))
    print("B",len(rowsB),Counter(b[-3] for b in rowsB))
    for k,n,x,s in [(3,0,0,"unit"),(3,0,1,"outside"),(3,0,3,"atom"),(3,0,27,"reducible"),
                    (3,1,27,"atom"),(3,2,27,"atom"),(4,0,32,"atom"),(8,0,32,"atom"),(3,0,32,"outside")]:
        row=shift(k,n,x)
        assert row[-3]==s
        print(row)
    assert shift(3,0,27)[-2:]==(4,7)
    assert [(k,n) for k in range(3,33) for n in range(5) if shift(k,n,32)[6]]==[(4,0),(4,1),(8,0),(16,0),(32,0)]
    for k,n,x in [(0,0,1),(2,0,1),(3,-1,1),(3,0,-1)]:
        try: shift(k,n,x)
        except ValueError: pass
        else: raise AssertionError
    T=lambda x:x+1
    for x,y in product(range(290),repeat=2):
        assert T(x)*T(y)==T(x+y+x*y)
    assert T(3)*T(6)!=T(3*6)
    for m,pairs in [(3,([4,25],[10,10])),(8,([105]*2,[9,25,49])),(9,([10]*6,[64,15625])),
                    (4,([33,33],[9,121])),(8,([33,33],[9,121])),(8,([33]*4,[9,9,121,121]))]:
        from math import prod
        assert prod(pairs[0])==prod(pairs[1])
        assert all(hilbert(y,m)[-3]=="atom" for side in pairs for y in side)
    for m in [3,9,27,81]:
        print("mod",m,": 33,17,289 =",33%m,17%m,289%m)
    for k in range(3,101):
        B=k**3-k
        assert all(k**(n+3)-k**(n+1)==k**n*B for n in range(16))
        assert all(k**(n+1)%B==(k if n%2==0 else k*k) for n in range(16))
        assert (k**4-k**2)%B==0
    for y in range(1,20001):
        assert (y==1 or y%24==9)==(y==1 or (y%3==0 and y%8==1))

def lengths():
    # Ordinary value residue for discovery, with splits by all divisors (exponent vectors).
    # Prior states are available by lexicographic order. No atom classification is assumed.
    L={(0,0):{0}}
    rows=[]
    for a,b in product(range(41),repeat=2):
        if (a,b)==(0,0):continue
        y=3**a*11**b
        if y%24!=9:continue
        splits=set()
        for i in range(a+1):
            for j in range(b+1):
                if (i,j)==(0,0) or (i,j)==(a,b):continue
                splits.update(c+d for c in L.get((i,j),()) for d in L.get((a-i,b-j),()))
        L[a,b]=splits or {1}
        pred={a//2} if b==0 else set(range(a//2+1,min(a,(a+b)//2)+1))
        assert L[a,b]==pred
        rows.append((a,b,y," ".join(map(str,sorted(L[a,b])))))
    table("M9_24_lengths.csv","exp3 exp11 value lengths",rows)
    print("M(9,24) verified exponent pairs",len(rows),"diagonal 1..40")
    print("33^N lengths, N=1..8",[sorted(L[i,i]) for i in range(1,9)])
    assert L[1,3]=={1} and 33**3==9*3993

def text(x):return mp.nstr(x,26)
def analytic():
    rows=[]
    for K in (2,3,4,6,8,9,24,27,81):
        for s in (2,3,4):
            def W(a):return mp.zeta(s,mp.mpf(a)/K)/K**s
            D=W(1)-W(K-1)
            R=mp.zeta(s)-W(K)-W(1)-W(K-1) if K>=3 else None
            assert (D>0 if K>2 else D==0)
            if K>=3:
                assert abs(R-sum(W(i) for i in range(2,K-1)))<mp.mpf("1e-55")
                if K==3: R=mp.mpf(0)
            if s==3:
                t=mp.pi/K
                assert abs(D-t**3*mp.cot(t)/mp.sin(t)**2)<mp.mpf("1e-55")
            rows.append((K,s,text(D),text(R) if R is not None else "NA"))
    table("signed.csv","K s signed_difference remaining_weight",rows)
    print("signed comparisons",len(rows))
    pi=mp.pi
    golden=(1+mp.sqrt(5))/2
    gamma=mp.zeta(3)/(pi*mp.e*golden)
    limit=mp.zeta(3)/(4*pi**3)
    assert abs(gamma-4*pi**2/(mp.e*golden)*limit)<mp.mpf("1e-55")
    print("gamma*", text(gamma),"gamma* - 1/12",text(gamma-1/mp.mpf(12)))
    rows=[]
    for N in (2,3,4,8,12,24,48,96,192,384,768):
        u=[1/(2*N*mp.sin(pi*j/N)) for j in range(1,N)]
        Z1=mp.fsum(x**2 for x in u)
        Z3=mp.fsum(x**3 for x in u)
        C=N*mp.cot(pi/(2*N))/(2*pi)-N**2/pi**2
        assert abs(C-(sum(1/x for x in u)/(4*pi)-N**2/pi**2))<mp.mpf("1e-52")
        for k in {1,N//3,N//2}:
            phase=sum(4*mp.sin(mp.pi*j*k/N)**2*x**2 for j,x in enumerate(u,1))
            assert abs(phase-mp.mpf(k)*(N-k)/N**2)<mp.mpf("1e-53")
        assert abs(Z1-(1-mp.mpf(1)/N**2)/12)<mp.mpf("1e-55")
        assert mp.mpf(1)/6-1/(12*mp.mpf(N)**2)<Z1-C<mp.mpf(1)/6
        avg=sum(F(j*(N-j),N*N) for j in range(N))/N
        assert avg==F(N**3-N,6*N**3)
        assert abs(2*Z1-mp.mpf(avg.numerator)/avg.denominator)<mp.mpf("1e-55")
        rows.append((N,*map(text,(Z1,Z3,Z3-limit,C,Z1-C)),str(avg)))
    table("ring.csv","N Z1 Z3over2 Z3over2_error subtracted signed_gap mean_resistance_exact",rows)
    print("unit loop traces",len(rows), "max N",rows[-1][0])

def contrast(v):return [sum(v)-3*x for x in v]
def zeros():
    for M in range(2,49):
        sols=[(u,v) for u,v in product(range(M),repeat=2) if all(x%M==0 for x in contrast([0,u,v]))]
        assert len(sols)==gcd(M,3)
        if M in (12,24):print("angular kernel anchored at 0 modulo",M,sols)
        units=[j for j in range(1,M) if gcd(j,M)==1]
        def identity(u,v):
            x=(1,u,v)
            return all((u*v-i**3)%M==0 for i in x)
        actual=[(1,u,v) for u,v in product(units,repeat=2) if identity(u,v)]
        predicted=[(1,r,r**2%M) for r in units if r**3%M==1]
        assert actual==predicted
        if M in (3,8,9,27):print("multiplicative kernel anchored at 1 modulo",M,actual)
    assert contrast([-4,0,4])==[12,0,-12]
    assert contrast([-2,0,2])==[6,0,-6]
    for v in product(range(-5,6),repeat=3):
        g=contrast(v)
        assert sum(g)==0 and contrast(g)==[-3*x for x in g]
        assert (g==[0]*3)==(len(set(v))==1)
    def R(t):return t*(1-t)
    from itertools import combinations
    hits=[]
    maxmean=F(0)
    for i,j in combinations(range(1,24),2):
        x=[F(0),F(i,24),F(j,24)]
        distances=[R(abs(a-b)) for a,b in combinations(x,2)]
        if sum(distances)/3==F(1,6):hits.append((0,i,j))
        assert not all(u==F(1,6) for u in distances)
        for w in [[F(1,3)]*3,[F(1,7),F(2,7),F(4,7)]]:
            y=[sum(w[:k])+w[k]/2 for k in range(3)]
            z=[a-b for a,b in zip(x,y)]
            var=sum(p*b*b for p,b in zip(w,z))-sum(p*b for p,b in zip(w,z))**2
            mean=sum(w[a]*w[b]*R(abs(x[a]-x[b])) for a,b in product(range(3),repeat=2))
            assert mean==(1-sum(p**3 for p in w))/6-2*var
            maxmean=max(maxmean,mean)
    print("24-site triples anchored at 0, mean over distinct pairs 1/6",hits)
    print("24-site maximum independent-sample mean tested",maxmean)
    assert maxmean==F(4,27)
    assert hits==[(0,4,8),(0,4,20),(0,16,20)]

if __name__=="__main__":
    if not __debug__:raise RuntimeError("run with assertions enabled")
    print("Python",sys.version,"mpmath",mp.__version__,"dps",mp.mp.dps)
    count_tests()
    lengths()
    analytic()
    zeros()
    print("All checks passed.")
