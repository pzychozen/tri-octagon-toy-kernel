"""Reproduce the discrete list and interval-check the associated launches.
Only t_approx is for display. The discrete enumeration uses integer fractions.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import csv
from enclose import compare,P,A,ctx,aq,one

def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))
def closest(n):
    # Find the greatest divisor at or below sqrt(n), independent of Lean's test.
    d=next(a for a in range(isqrt(n),0,-1) if n%a==0)
    return d,n//d
def candidates():
    lo,hi=Q(3,50),Q(1,16)
    found=[]
    for k in range(2,3318):
        u,v=closest(k+1)
        q=Q(v-u,k+u+v)
        if lo<=q<=hi:
            assert u<=14 and v<=237
            found.append((k,u,v,q))
    assert len(found)==len(set(z[3] for z in found))==32
    assert max(found)[0]==3261
    assert [k for k,u,v,q in found if q==lo]==[309]
    assert all(q<hi for k,u,v,q in found)
    possible=[]
    for k,u,v,q in found:
        p=(15+14*q)/(1-16*q)
        if p.denominator==1:possible.append((k,int(p)))
    print('Integral continuations',possible)
    assert [(k,p) for k,p in possible if prime(p)]==[(23,523)]
    for p in range(397,524):
        if prime(p):
            k=15*p-1
            assert closest(k+1)==(15,p)
            found.append((k,15,p,Q(p-15,16*p+14)))
    return found

def root(q):
    if q==Q(3,50):return A(0)
    d=aq(1-Q(3,50)/q).sqrt()
    t=(4*d/(1-d)).sqrt()
    assert 0<t<1
    if q==Q(2,33):assert (3*t).contains(2)
    return t

def main():
    points=candidates()
    data={}
    with compare('steps.csv') as f:
        out=csv.writer(f)
        out.writerow('K u v q M t_approx U_plus H_plus U_minus H_minus'.split())
        for k,u,v,q in points:
            ctx.prec=3600
            t=root(q)
            if q not in data:
                data[q]=[n for signed in (t,-t) for n in one((signed,1,True))[4:6]]
            out.writerow([k,u,v,str(q),str(Q(1,200)/q),float(t),*data[q]])
    assert data[Q(2,33)]==[201,202,202,201]
    for r in (Q(2,3),Q(-2,3)):
        print('Exact rational preparation',one((r,1,True)))
    assert data[Q(3,50)]==[197,196,197,196]
    print(len(points),'steps,',len(data),'distinct ratios,',len(data)*2-1,'different signed locations')
    print('Different U parity on reflection:',sum(a%2!=b%2 for a,_,b,_ in data.values()))
    grid=list(csv.DictReader((P/'visits.csv').open()))
    for norm in ('1','0'):
        seq=[int(r['U']) for r in grid if r['matched']==norm and r['opposite']=='1']
        assert len(seq)==513
        print('matched',norm,'parity changes by half-axis',
            [sum((b-a)%2 for a,b in zip(sl,sl[1:])) for sl in (seq[:257],seq[256:])])
    for r in grid:
        if r['opposite']=='1' and Q(r['t']) in [0,1,-1,Q(1,2),Q(-1,2)]:
            print(r['t'],r['matched'],r['U'],r['H_U'],r['M1'])

if __name__=='__main__':main()
