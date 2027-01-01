"""Independent product scan. All roots represented by their exact squares."""
from math import isqrt
from collections import defaultdict
from itertools import count
import sys
def direct(k,unit=False):
    d=1 if unit else k+1
    # A universal witness (1,(1+k)^2) vs (1+k,1+k), or
    # (1+k, (1+k)(1+2*k)) vs (1+2*k,(1+k)^2).
    cap=(k+1)**2*(1 if unit else 1+2*k)
    w=defaultdict(list)
    for a in range(d,isqrt(cap)+1,k):
        for b in range(a,cap//a+1,k):
            w[a*b].append((a,b))
    q=min(x for x,s in w.items() if len({a+b for a,b in s})>=2)
    return {x:w[x] for x in sorted(w) if x<=q}
def prediction(k):
    d=k+1
    u=max(i for i in range(1,isqrt(d)+1) if d%i==0)
    v=d//u
    return d*(k+u)*(k+v),[(d,(k+u)*(k+v)),(d+k*u,d+k*v)]
def rank(t):
    k=t*t-1
    h=k*(t+1)+1
    return sum((h*h//(k*m+1)-1)//k-m+1 for m in range(1,t+2))-1
if __name__=="__main__":
    print(sys.version)
    for k in range(2,501):
        w=direct(k)
        q,s=prediction(k)
        assert max(w)==q and w[q]==s
        assert all(len(ls)==1 for x,ls in w.items() if x!=q)
        z=direct(k,True)
        assert z=={1+k*j:[(1,1+k*j)] for j in range(k+2)}|{(k+1)**2:[(1,(k+1)**2),(k+1,k+1)]}
        if k<=24:print(k,q,s,'N',len(w),'unit',max(z),len(z))
        if k==8:
            for x,ls in w.items():print(x,ls)
        if isqrt(k+1)**2==k+1:assert len(w)==rank(isqrt(k+1))
    print('t, N, kt')
    for t in range(2,1001):
        n=rank(t)
        assert (n==t*(t*t-1))==(t==3)
        if t<=12:print(t,n,t*(t*t-1))
    print('All tests passed.')
