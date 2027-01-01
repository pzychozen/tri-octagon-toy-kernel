"""Exact dyadic cross-state test. No angle evaluation. Input states are fixed floats."""
from pathlib import Path
import numpy as np
import math, os, json, hashlib, csv
from math import comb,isqrt
root=Path(os.environ.get('TRACE','../work'))
def ok(c):
    if not c:raise ArithmeticError('witness condition failed')
data=Path('enclosures.json').read_bytes()
ok(hashlib.sha256(data).hexdigest()=='0d1dda7e18bbdf677f2228664adc22780b9330ada96a7923ee01603fbb63508d')
h=[list(map(int,x))for x in json.loads(data)['binary_c_endpoint_numerators']]
h[0]=[2*t for t in h[0]]
u=[10000000,1195078,221777,44838,9310,1952,411]
for r in range(1,7):
    upper=sum(max(((-1)**abs(j))*comb(2*r,r+j)*a for a in h[abs(j)])for j in range(-r,r+1))
    ok(upper*10**14<h[0][0]*u[r]**2)
Cap=sum(comb(6,k)*u[k]*u[6-k] for k in range(7))
ok(Cap<1385*10**8)
print('Sixth-difference ceiling',Cap,'/ 10^14')
D=10**22
def dot(a,b):
    # Each input is binary32. Binary64 multiplication is exact. Every scalar
    # product term must become an exact integer under a common power of two.
    p=np.ldexp(a*b,128)
    ok(np.isfinite(p).all() and np.equal(np.trunc(p),p).all())
    return sum(map(int,p.tolist()))
def block(name):
    with np.load(root/f'raw{name}.npz') as f:
        v=[f[f'arr_{k}'] for k in range(4)]
    ok(all(x.dtype==np.complex64 for x in v))
    w=np.concatenate([np.ascontiguousarray(z).view(np.float32).reshape(65,-1)for z in v],axis=1)
    ok(w.shape==(65,98496))
    return w.astype(np.float64)
def inner(a,b):
    v=dot(a,b)
    l=dot(a,a)*dot(b,b)
    ok(l>0)
    f=isqrt(v*v*D*D//l)
    ok(f*f*l<=v*v*D*D<(f+1)**2*l)
    return f if v>=0 else -f-1
def run(i,d):
    a=block(f'{i}0{d}');b=block(f'{i}1{d}')
    cm=[inner(x,y)for x,y in zip(a,b)]
    def lower(t):
        return max(0,abs(sum((-1)**k*comb(6,k)*cm[t+k] for k in range(7)))-64)
    p=max(range(59),key=lower)
    dv=lower(p)-Cap*(D//10**14)
    ok(lower(0)*10**14>D*Cap)
    return [i,d,lower(0),p,lower(p),dv//64]
rows=[run(i,d) for i in (1,2) for d in (0,1)]
with open(root/'shared.csv','w',newline='') as f:
    w=csv.writer(f);w.writerow(['reader','drive','initial_lower_1e-22','strongest_start','strongest_lower_1e-22','required_distortion_lower_1e-22'])
    for row in rows:
        w.writerow(row)
        i,d,b,p,c,e=row
        print(i,d,'initial',b/D,'strongest at',p,c/D,'necessary distortion',e/D)
