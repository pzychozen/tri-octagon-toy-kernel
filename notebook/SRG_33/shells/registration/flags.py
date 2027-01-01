"""Three equal octad measurements, flags, Gray parity, and angular symmetries."""
from itertools import product
from fractions import Fraction
from math import prod
from pathlib import Path
import runpy
if not __debug__:raise ValueError("enable assertions")
home=Path(__file__).resolve().parent
source=runpy.run_path(str(home.parent/'independent/theta/check.py'))
C={h:source['golay'](source['path_family'](h)) for h in (1,-1)}
def gray(k): return k^(k>>1)
def angle(j,k):return (8*j+3*k)%24
flags={angle(j,k):8*j+gray(k) for j,k in product(range(3),range(8))}
assert len(flags)==len(set(flags.values()))==24
assert all((label%8).bit_count()%2==n%2 for n,label in flags.items())
# The full-coordinate integer coset at norm 4 always has a zero.
# One entry ±2 or four entries ±1 are the only possible patterns.
units=[]
for i in range(8):
    zlist=[]
    for signs in product([-1,1],repeat=8):
        z=[s*(3 if j==i else 1) for j,s in enumerate(signs)]
        if sum((x-1)//2 for x in z)%2: continue
        assert sum(x*x for x in z)==16 and prod(z)==-3
        zlist.append(prod(z))
    assert len(zlist)==128
    units.append(Fraction(2*sum(zlist),3*256))
assert units==[-1]*8 and 3*sum(units)==-24
def mask(indices):return sum(1<<f for f in indices)
for p in (0,1):
    slots=[flags[n] for n in range(p,24,2)]
    word=mask(slots)
    assert word in C[1]&C[-1] and word.bit_count()==12
    assert word==(105 if p==0 else 150)*0x010101
    print('parity',p,'flags',slots,'dodecad',hex(word),'signed sum',sum(units[f%8] for f in slots))
def code_action(image):
    # A binary coordinate permutation is linear, so checking a basis suffices.
    def test(a,b):
        rows={}
        for x in sorted(C[a]):
            y=x
            while y and y.bit_length() in rows:y^=rows[y.bit_length()]
            if y:rows[y.bit_length()]=y
        assert len(rows)==12
        return all(mask(image[j] for j in range(24) if (x>>j)&1) in C[b] for x in rows.values())
    inside=test(1,1),test(-1,-1)
    across=test(1,-1),test(-1,1)
    assert inside[0]==inside[1] and across[0]==across[1] and not (inside[0] and across[0])
    return 'fix' if inside[0] else 'swap' if across[0] else 'neither'
def motion(direction,n):
    return {f:flags[(n+direction*i)%24] for i,f in flags.items()}
for d in (1,-1):
    statuses={n:code_action(motion(d,n)) for n in range(24)}
    print('angle action',d,'*slot + shift', {a:[n for n,v in statuses.items() if v==a] for a in ('fix','swap','neither')})
    if d==1:assert all(v==('neither' if n%2 else 'swap' if n%4 else 'fix') for n,v in statuses.items())
rot=motion(1,2)
assert all(rot[8*j+gray(k)]==8*((j+1)%3)+gray((k+6)%8) for j,k in product(range(3),range(8)))
def perm(v):return ((v^1)&1)|((v&4)>>1)|((v&2)<<1)^4
assert [perm(v) for v in range(8)]==[5,4,1,0,7,6,3,2]
assert all(rot[i]%8==perm(i%8) for i in range(24))
# Positive spatial quarter turn (x,y,z) -> (-y,x,z) and a channel cycle.
def spin(i):
    j,v=divmod(i,8)
    return 8*((j+1)%3)+(v&4)+((v&1)<<1)+(1-((v>>1)&1))
assert code_action({i:spin(i) for i in range(24)})=='fix'
for i in (0,4):
    cyc=[i]
    while spin(cyc[-1])!=i:
        assert spin(cyc[-1]) not in cyc
        cyc.append(spin(cyc[-1]))
    assert len(cyc)==12 and all((j&4)==i for j in cyc)
    assert mask(cyc) not in C[1]|C[-1]
    print('proper quarter turn and channel cycle',cyc,'not a dodecad')
q=sorted({(1+8*i)*(1+8*j) for i in range(1,16) for j in range(1,16) if (1+8*i)*(1+8*j)<=33**2})
assert len(q)==24 and q[11]==25**2
for label,xs in [('squared height mod 24',[v%24 for v in q]),('product index mod 24',[(v-1)//8%24 for v in q])]:
    print(label,len(set(xs)),'distinct labels',xs)
assert sum((v-1)//8%2==0 for v in q)==13
print('PASS')
