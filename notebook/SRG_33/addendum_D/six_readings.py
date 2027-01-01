"""An integer check of the six-reading bound. Only --trace requires NumPy.

Run with the path of enclosures.json, optionally followed by --trace <folder>.
If supplied, that folder must hold the eight local raw*.npz files from sample.py.
No raw readings or sample identifiers are written by this script.
"""
from argparse import ArgumentParser
from hashlib import sha256
from json import loads
from math import isqrt
from pathlib import Path

W = (5774, -26906, 51110, -49431, 24323, -4867)
SCALE = 10**30
HASH = '0d1dda7e18bbdf677f2228664adc22780b9330ada96a7923ee01603fbb63508d'

def check(value):
    if not value:
        raise ArithmeticError('inconclusive witness')

def target(path):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == HASH)
    h = [tuple(map(int,v)) for v in loads(raw)['binary_c_endpoint_numerators'][:6]]
    h[0] = tuple(2*t for t in h[0])
    check(len(h)==6 and all(0 < x <= y for x,y in h))
    # T_ij=h_|i-j|/h_0. First bound the numerator, retaining signed terms.
    cap = 6*sum(max(a*b*r*r for r in h[abs(i-j)]) for i,a in enumerate(W)
                for j,b in enumerate(W))
    denom = h[0][0]**2
    check(0 < cap*1000**2 < 7945**2*denom)
    print('Target weighted sum magnitude < 7.945 < 8')

def read(path):
    import numpy as np
    with np.load(path, allow_pickle=False) as f:
        values = [f[f'arr_{i}'][:6] for i in range(4)]
    check(all(a.dtype==np.complex64 for a in values))
    # Exact binary32 to binary64 scaling. Reject any noninteger component.
    x = np.concatenate([np.ascontiguousarray(a).view(np.float32).reshape(6,-1)
                         for a in values],axis=1)
    check(x.shape==(6,98496))
    y = np.ldexp(x.astype('float64'),80)
    check(np.isfinite(y).all() and np.equal(y,np.rint(y)).all())
    return [list(map(int,row)) for row in y]

def inner(a,b):
    dot = sum(x*y for x,y in zip(a,b))
    d = sum(x*x for x in a)*sum(y*y for y in b)
    check(d>0)
    p = (dot*SCALE)**2
    f = isqrt(p//d)
    check(f*f*d <= p < (f+1)**2*d)
    return f if dot>=0 else -f   # absolute error less than one unit

def compare(base):
    bounds = []
    for r in ('1','2'):
        for d in ('0','1'):
            x,y = (read(base/f'raw{r}{s}{d}.npz') for s in ('0','1'))
            est = sum(w*inner(a,b) for w,a,b in zip(W,x,y))
            bounds.append(abs(est)-sum(map(abs,W)))
    check(len(bounds)==4 and min(bounds)*1000 > 9796*SCALE)
    print('Four local pairs passed. Every weighted sum magnitude > 9.796 > 8')

if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('enclosures',type=Path)
    p.add_argument('--trace',type=Path)
    args = p.parse_args()
    target(args.enclosures)
    if args.trace is not None:
        compare(args.trace)
    else:
        print('Private observation bounds skipped.')
