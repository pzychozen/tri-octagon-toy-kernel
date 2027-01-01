"""Exact finite checks for Three Starting Points, One Observable Height.
Use Python 3.10+ with assertions enabled. No network or nonstandard packages.
The checks supplement the proofs. They never approximate a square root.
"""
from pathlib import Path
import csv
from math import isqrt
from collections import Counter
from fractions import Fraction as F
import sys

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")
out = Path(sys.argv[1] if len(sys.argv) > 1 else 'check_output')
out.mkdir(exist_ok=True, parents=True)

def table(name, heading, rows):
    with (out / (name+'.csv')).open('w', newline='', encoding='utf-8') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(heading.split())
        w.writerows(rows)

def allowed_pairs(h, m=8):
    """Direct enumeration up to the midpoint. Preserve both orders."""
    q = h*h
    ans = []
    for a in range(m+1, h+1, m):
        b, r = divmod(q, a)
        if r == 0 and b > 1 and b % m == 1:
            ans.append((a,b))
            if b != a:
                ans.append((b,a))
    return sorted(ans)

def G(w):
    return tuple(sum(w) - 3*x for x in w)

def shifted(starts,s,t):
    return tuple((a+s)*(b+t) for a,b in starts)

# Independently construct all permitted heights from small ordinary primes.
limit = 4096
primes = [i for i in range(3,limit+1,2)
          if all(i%j for j in range(3,isqrt(i)+1,2))]
predicted = {}
def record(n, family):
    if n <= limit:
        assert n not in predicted
        predicted[n] = family
for i,p in enumerate(primes):
    if p%8 == 1:
        record(p**2, 'p^2')
    else:
        record(p**4, 'p^4')
        for q in primes[i+1:]:
            if p*q>limit: break
            if p%8 == q%8: record(p*q, 'pq')
rows=[]
for h in range(1,limit+1):
    pairs=allowed_pairs(h)
    assert (len(pairs)%2==1)==(h>1 and h%8==1)
    assert (len(pairs)==3)==(h in predicted)
    rows.append([h,len(pairs),predicted.get(h,'-'),' '.join(f'{a}*{b}' for a,b in pairs)])
table('classification','h count family ordered_pairs',rows)
assert min(predicted)==33
starts=allowed_pairs(33)
assert starts==[(9,121),(33,33),(121,9)]
assert [(a,b) for a,b in starts if a%24==b%24==9]==[(33,33)]
assert allowed_pairs(21,4)==[(9,49),(21,21),(49,9)]
assert all(len(allowed_pairs(x,4))!=3 for x in range(1,21))
assert all(not any(y%d==0 and (y//d)%8==1 for d in range(9,isqrt(y)+1,8)) for y in (9,33,121))
R=tuple(F(a+b,2) for a,b in starts)
X=tuple(F(a-b,2) for a,b in starts)
assert R==(65,33,65) and X==(-56,0,56) and G((33,33,33))==(0,0,0)
assert G(R)==(-32,64,-32) and G(X)==(168,0,-168)
assert shifted(starts,1,1)==(1220,1156,1220)
assert shifted(starts,8,8)==(2193,1681,2193)
assert shifted(starts,8,0)==(2057,1353,1161)
assert shifted(starts,1,0)==(1210,1122,1098)
assert shifted(starts,24,88)==(6897,6897,14065)
trials=[]
for s in range(65):
    for t in range(65):
        v=shifted(starts,s,t)
        assert v[0]-v[1]==8*(11*s-3*t) and v[2]-v[1]==8*(11*t-3*s)
        assert v[0]-v[2]==112*(s-t)
        double=(s==t or 11*s==3*t or 11*t==3*s)
        assert len(set(v))==(1 if s==t==0 else 2 if double else 3)
        assert G(v)==tuple((s+t)*gr+(t-s)*gx for gr,gx in zip(G(R),G(X)))
        trials.append([s,t,*v,len(set(v))])
table('translation','s t Qminus Qzero Qplus distinct',trials)
for a,b in starts:
    b2=((a+8)*b-a*b)//8
    assert b2==b and a*b//b2==a
# Exact power and sign comparisons.
powers=[]
for k in range(3,501):
    for n in range(10):
        K=k**(n+1)
        D=K*(k+k*k)
        v=(D-K,D,D+K)
        assert G(v)==(3*K,0,-3*K)
        assert (F(K,D)==F(1,12))==(k==3)
        assert all(x%(k*K)==0 for x in G(v))==(k==3)
        assert G(v)==G(tuple(x+1 for x in v))
        assert all((x+1)%K==1 for x in v)
        assert [(x+1)%(k*K)==1 for x in v]==[False,True,False]
        if n==0: assert v[0]==k*k+(k**3-k)
        powers.append([k,n,K,*v,F(K,D),*(x%(k*K) for x in G(v))])
table('powers','k n K minus center plus K_over_D Gminus_mod_next Gzero_mod_next Gplus_mod_next',powers)
assert 33*39==1287 and 36**2==1296
assert F(33-39,33+39)==F(-1,12)
assert isqrt(143)**2!=143
report = [
    f'PASS: ordered pair counts and height classification, h = 1 to {limit}.',
    f'Three-state heights: {len(predicted)}. First ten: {sorted(predicted)[:10]}.',
    f'Families: {sorted(Counter(predicted.values()).items())}.',
    f'Starts at h = 33: {starts}.',
    f'PASS: {len(trials)} nonnegative integer translations, s,t from 0 through 64.',
    f'Distinct readings and frequency: {sorted(Counter(r[-1] for r in trials).items())}.',
    f'PASS: {len(powers)} power comparisons, k from 3 through 500, n from 0 through 9.',
    'PASS: arithmetic examples, residues, G identities and one-step recovery.',
    'Checks use integers and exact fractions. See the paper for the general proofs.'
]
(out/'summary.txt').write_text('\n'.join(report)+'\n',encoding='utf-8')
print(*report,sep='\n')
