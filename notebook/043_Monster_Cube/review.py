"""Research 043. Read archive data only, independently check geometry and the local label dictionary."""
from pathlib import Path
from collections import Counter
from zipfile import ZipFile
from hashlib import sha256
from itertools import combinations, permutations
import csv, json, sys
import numpy as np
from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
LAB = HERE.parent/'TriOcta_Lab'
sys.path.insert(0, str(LAB))
from kernel_physics.geometry import folded_module, CENTROID
from v40.dual_tetra_mapper import DualTetraConfig, dual_tetra_vertices
src = HERE/'originals'
archive, = src.glob('*.zip')
digest = lambda b: sha256(b).hexdigest()
print('Archive SHA256', digest(archive.read_bytes()))
with ZipFile(archive) as z:
    root = z.namelist()[0].split('/')[0]+'/'
    def read(name): return z.read(root+name)
    lines = read('MANIFEST.sha256').decode('utf-8-sig').splitlines()
    for line in lines:
        key, name = line.split('  ',1)
        assert digest(read(name)) == key, name
    assert len(z.namelist())==len(set(z.namelist()))==len(lines)+1
    print('Manifest matches',len(lines),'entries excluding manifest.')
    for p in sorted(src.glob('*.pdf')):
        id = p.name.split('_')[2]
        assert p.read_bytes()==read('output/pdf/Monster_Paper_'+id+'_v0.1.pdf')
        pages = PdfReader(p).pages
        print('Paper',id,len(pages),'pages, matches',digest(p.read_bytes()))
    def result(name):
        return json.loads(read('frozen/checkpoint_17/monster_'+name+'_results.json'))
    graph = set(map(tuple,result('selection')['locality']['graph_edges']))
    stats = result('griess')['graph']
    print('CP02 spherical candidate',result('spherical')['sphere'])

I = range(3)
V = range(8)
P = np.array([[1-2*((v>>j)&1) for j in I] for v in V])
U = P/np.sqrt(3)
def verify(a,b): np.testing.assert_allclose(a,b,rtol=0,atol=2e-14)
a,b = dual_tetra_vertices(DualTetraConfig())
labels = [P.tolist().index(x) for x in (np.vstack([a,b])/DualTetraConfig().scale).tolist()]
assert labels==[0,6,5,3,7,1,2,4]
assert sum(1<<v for v in labels[:4])==105
assert sum(1<<v for v in labels[4:])==150
print('Lab tetrahedra in supplied order',labels[:4],labels[4:])
assert sorted((120*j+45*k)%360 for j in I for k in V)==list(range(0,360,15))
angles = [k^(k>>1) for k in V]
flags,links=[],set()
for v in V:
    for j in I:
        owner = np.eye(3,dtype=int)[j]*P[v,j]
        # CP02 outward orientation of the one-cap patch. One incident edge qualifies.
        d, = [d for d in I if d!=j and owner@np.cross(P[v],P[v^(1<<d)])>0]
        end = v^(1<<d)
        other = 3-j-d
        flag, rev = 8*j+v, 8*other+end
        flags.append([flag,j,v,end,rev,other,angles.index(v),(120*j+45*angles.index(v))%360])
        links.add(tuple(sorted((flag,rev))))
triangles = {pair for v in V for pair in combinations([8*j+v for j in I],2)}
assert len(links)==12 and len(triangles)==24 and links|triangles==graph
assert Counter(q for e in graph for q in e)==Counter({q:3 for q in range(24)})
print('Oriented graph matches CP06, same-start and reverse edges',len(triangles),len(links))
with (HERE/'flags.csv').open('w',newline='',encoding='utf8') as f:
    out=csv.writer(f)
    out.writerow('label channel start end reverse_label boundary_axis gray_slot historical_angle_deg'.split())
    out.writerows(sorted(flags))

def span(words):
    code={0}
    for w in words: code|={x^w for x in code}
    return code

stars=span(sum(1<<z for z in [v,v^1,v^2,v^4]) for v in V)
paths={1:set(),-1:set()}
for v in V:
    for i,j,k in permutations(I):
        h=(-1)**(v.bit_count()+int((j-i)%3==2))
        paths[h].add(sum(1<<z for z in (v,v^(1<<i),v^7^(1<<k),v^7)))
assert len(stars)==16 and {105,150}.isdisjoint(stars)
D={s:span(w) for s,w in paths.items()}
assert D[1]&D[-1]=={0,105,150,255}
codes={}
for h in (1,-1):
    assert len(paths[h])==12 and len(D[h])==16 and stars&D[h]=={0,255}
    codes[h]={(a^c)|((b^c)<<8)|((a^b^c)<<16) for a in stars for b in stars for c in D[h]}
    assert Counter(x.bit_count() for x in codes[h])=={0:1,8:759,12:2576,16:759,24:1}
    assert all(t*0x010101 in codes[h] for t in (105,150))
    print('Sign',h,'unmarked code, words',len(codes[h]),'both repeated tetrahedra weight 12')
    for u in range(4):
        old = [sum(1<<(8*j+v) for v in V if v>>j&1==bit) for j in I for bit in [0,1]]
        new=old.copy()
        for j in I:
            x=u^(1<<j)
            for off in (0,1): new[2*j+off]^=(1<<(8*j+x))|(1<<(8*j+(x^7)))
        assert [sum((x|y) in codes[h] for x,y in combinations(z,2)) for z in (old,new)]==[3,15]
print('Port-pair octads 3 -> 15 across all four diagonal choices in both hands')
for name,axis,move in [('label exchange 0/2',[2,1,0],False),('spatial 120 degrees',[1,2,0],True),
                       ('mirror 0/2',[2,1,0],True)]:
    def label(q):
        j,v=divmod(q,8)
        w=sum(((v>>i)&1)<<axis[i] for i in I) if move else v
        return axis[j]*8+w
    image={tuple(sorted(map(label,pair))) for pair in graph}
    moved={sum(1<<label(q) for q in range(24) if x>>q&1) for x in codes[1]}
    print(name, 'same-start',len(image&triangles),'reverse',len(image&links),
          'words shared with + and -',len(moved&codes[1]),len(moved&codes[-1]))
    if not move: assert moved==codes[1] and not image&links
    if not move:
        assert all({sum(1<<label(q) for q in range(24) if x>>q&1) for x in code}==code
                   for code in codes.values())
        print('Block exchange 0/2 preserves each of the two complete word sets')
    if name.startswith('spatial'): assert image==graph and moved==codes[1]
    if name.startswith('mirror'): assert moved==codes[-1]

# Paper II, 2 x 2 x 2 open box. Each local Type II code is its own parity check space.
def rank(rows):
    pivots={}
    for w in rows:
        while w:
            j=w.bit_length()-1
            if j not in pivots:
                pivots[j]=w
                break
            w ^= pivots[j]
    return len(pivots)

def reconnect(x):
    for j in I:
        i=8*j+(1<<j)
        k=8*j+((1<<j)^7)
        if ((x>>i)^(x>>k))&1: x^=(1<<i)|(1<<k)
    return x
links_box,external=[],[]
for cell in V:
    for j in I:
        for v in V:
            slot=1<<(24*cell+8*j+v)
            if ((cell^v)>>j)&1:
                if (v>>j)&1:
                    links_box.append(slot|(1<<(24*(cell^(1<<j))+8*j+(v^(1<<j)))))
            else:
                external.append(slot)
assert (len(links_box),len(external))==(48,96)
for model,permute,expected in [('normal',int,(49,1,48)),('star d=0',reconnect,(53,5,48))]:
    basis={}
    for h in D:
        basis[h]=[]
        for word in sorted(codes[h]):
            if rank(basis[h]+[permute(word)])>len(basis[h]): basis[h].append(permute(word))
            if len(basis[h])==12: break
    observed=Counter()
    for signs in range(256):
        rows=links_box+[word<<(24*n) for n in V for word in basis[1-2*((signs>>n)&1)]]
        whole=192-rank(rows)
        hidden=192-rank(rows+external)
        observed[(whole,hidden,whole-hidden)]+=1
    assert observed=={expected:256}
    print('2x2x2 all 256 hand fields',model,'(total, hidden, boundary)',expected)

# New placement proposal. The shell uses centered points, exactly as in TriOcta Lab.
mesh=folded_module()
shell=np.array(mesh.vertices,float)-np.array(CENTROID,float)
N=np.array([mesh.face_normal(i) for i in I],float)
centers=np.array([shell[list(face)].mean(0) for face in mesh.faces])
d=np.sqrt(3)/6
verify(centers,N*d)
z=np.array([0,0,1.])
R=np.sqrt(2/3)*N.T+z[:,None]/np.sqrt(3)
verify(R.T@R,np.eye(3));verify(np.linalg.det(R),1)
verify(R@U[0],z)
for j in I:
    t=(np.eye(3)[j]-U[0]/np.sqrt(3))/np.sqrt(2/3)
    verify(R@t,N[j])
Q=U@R.T
verify((Q@N.T).max(axis=0),np.full(3,2*np.sqrt(2)/3))
verify(Q[[6,5,3]],2*np.sqrt(2)/3*N-z/3)
chart=np.array([[0,1,-1],[2,-1,-1],[1,1,1]],float)
chart/=np.linalg.norm(chart,axis=1)[:,None]
verify(np.linalg.det(chart),-1)
print('Proposed world frame, columns are cube axes (det = +1)',R,sep='\n')
print('Dual observer chart determinant',np.linalg.det(chart),'(display convention)')
print('Shell center-to-panel distance',d,'cube-only contact radius',d*3/(2*np.sqrt(2)))
s=.84
print('At s=.84 and outer radius d, cube support minus inner panel distance',d*(2*np.sqrt(2)/3-s))
print('Nesting with radii s*d and s²*d',s*d,s*s*d)
print('Minimum outer cube edge clearance to inner panel planes',s*d*(1-2*np.sqrt(2)/3))
scene=dict(shell=shell.tolist(),faces=mesh.faces,N=N.tolist(),R=R.tolist(),U=U.tolist(),
           Q=Q.tolist(),flags=sorted(flags),groups=[labels[:4],labels[4:]],d=d)
(HERE/'geometry.json').write_text(json.dumps(scene,indent=2),encoding='utf8')
template=HERE/'placement.template'
if template.exists():
    (HERE/'placement.html').write_text(template.read_text(encoding='utf8').replace('__SCENE__',json.dumps(scene)),encoding='utf8')
