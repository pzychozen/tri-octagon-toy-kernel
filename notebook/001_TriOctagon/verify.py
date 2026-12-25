"""Independent paper 001 checks. Run with Python in the torment environment.
No code is loaded from the PDF. The printed matrices are transcribed below.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
import platform
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCE = "851d69441a227fc9015e5581c395fa5743d6ced3125ba956a7c61689bf6a3ba4"
TOL = 1e-10
I = sp.eye(8)
E = [I[i, :] for i in range(8)]
z = sp.symbols("z")
sets = ("12 34 56 78", "13 24 57 68", "14 23 58 67")
def pair(code):
    return E[int(code[0])-1] + E[int(code[1])-1]
O = [[s*pair(k) for k in line.split() for s in (1,-1)] for line in sets]
selected = [v for group in O for v in group]
names = [sign+k for line in sets for k in line.split() for sign in ("+", "-")]
def stack(rows):
    return sp.Matrix.vstack(*rows)
def arr(M):
    return np.asarray(M, dtype=float)
def rows(M):
    return {tuple(r) for r in M.tolist()}
def small(v):
    return np.max(np.abs(v)) < TOL
def all_roots():
    return stack([a*E[i]+b*E[j] for i,j in combinations(range(8),2)
                  for a,b in product((1,-1),repeat=2)] +
                 [sp.Matrix([u])/2 for u in product((1,-1),repeat=8) if sum(u)%4==0])
roots = all_roots()
S = stack(selected)
base = [E[i]-E[i+1] for i in range(6)]
printed = base + [sp.Matrix([[-1]*7+[1]])/2, sp.Matrix([[1]*6+[-1,-1]])/2]
control = base + [E[5]+E[6], -sp.ones(1,8)/2]
def matrices(b):
    return [I-a.T*a for a in b]  # norm squared 2
def cox(b):
    return sp.prod(matrices(b)[::-1])
def root_check():
    D = rows(roots)
    assert len(D)==240 and len(rows(S))==24 and rows(S)<=D
    assert all(r.dot(r)==2 for r in printed+control+selected)
    assert [tuple(r) in D for r in printed] == [True]*6+[False,True]
    A, B = cox(printed), cox(control)
    phi = sp.cyclotomic_poly(30,z)
    assert A.T*A==I and A**30!=I and sp.gcd(A.charpoly(z).as_expr(),phi)==1
    assert A.inv()==sp.prod(matrices(printed))
    assert all(tuple(r) in D for r in control)
    assert B.charpoly(z).as_expr()==phi and B**30==I
    assert all(B**k!=I for k in (6,10,15))
    assert rows(roots*B.T)==D
    assert all(rows(roots*R.T)==D for R in matrices(control))
    assert I+B**10+B**20==sp.zeros(8)
    assert {int(sum(r)) for r in selected}=={-2,2}
    assert all(sum(a+b+c)!=0 for a,b,c in product(*O))
    def summary(b,C):
        return dict(basis=stack(b).tolist(),gram=(stack(b)*stack(b).T).tolist(),
                    root_indices_outside=[i+1 for i,r in enumerate(b) if tuple(r) not in D],
                    charpoly=str(C.charpoly(z).as_expr()),power30_is_identity=C**30==I,
                    common_factor_with_Phi30=str(sp.gcd(C.charpoly(z).as_expr(),phi)),
                    roots_kept=len(rows(roots*C.T) & D),
                    eigen_angles_degrees=sorted(np.angle(np.linalg.eigvals(arr(C)),deg=True).tolist()))
    return dict(listed_roots=len(rows(S)),printed=summary(printed,A),control=summary(control,B))
def projection(C):
    vals,V=np.linalg.eig(C)
    k=np.argmin(abs(vals-np.exp(2j*np.pi/30)))
    assert abs(vals[k]-np.exp(2j*np.pi/30))<TOL
    a,b=np.linalg.qr(np.column_stack((V[:,k].real,V[:,k].imag)))[0].T
    Q=np.column_stack((a,b))
    assert small(Q.T@Q-np.eye(2)) and small(C@Q-Q@(Q.T@C@Q))
    return Q
def ring_counts(X):
    # spread within each sorted cluster below TOL, separation above 100*TOL
    r=sorted(np.linalg.norm(X,axis=1))
    bins=[]
    for v in r:
        if not bins or v-bins[-1][0]>TOL:
            if bins:
                assert v-bins[-1][0]>100*TOL
            bins.append([float(v),0])
        bins[-1][1]+=1
    return bins
def step_angles(X):
    a=np.sort(np.angle(X[:,0]+1j*X[:,1],deg=True))
    return np.diff(np.r_[a,360+a[0]])
def map_counts(C):
    T=np.linalg.matrix_power(C,10)
    match=(arr(S)@T.T)[:,None,:]==arr(S)[None,:,:]
    return match.all(axis=2).reshape(3,8,3,8).sum(axis=(1,3)).tolist()
def controls():
    C=arr(cox(control))
    R=arr(roots)
    points=arr(S)
    Q=projection(C)
    X=points@Q
    rings=ring_counts(R@Q)
    assert [n for v,n in rings]==[30]*8
    for radius,_ in rings:
        plane=R@Q
        assert small(step_angles(plane[abs(np.linalg.norm(plane,axis=1)-radius)<TOL])-12)
    results=dict(control_rings=rings,selected_rings=ring_counts(X),
        coordinates={name:v.tolist() for name,v in zip(names,X)},
        angle_steps_deg=[step_angles(o).tolist() for o in X.reshape(3,8,2)],
        C10_hits_rows_source_columns_destination=map_counts(C),
        heights_unsigned=np.sqrt(2-np.sum(X**2,axis=1)).tolist(),
        minimum_norm_A_plus_B_plus_C=min(np.linalg.norm(a+b+c) for a,b,c in product(*X.reshape(3,8,2))))
    # Test all 8! orderings of this same control basis. Products are dyadic.
    # Use exact integer matrices 4*R and common denominator 4**8.
    RR=[np.rint(4*arr(r)).astype(np.int64) for r in matrices(control)]
    products={}
    for p in permutations(range(8)):
        m=RR[p[0]]
        for j in p[1:]:
            m=RR[j]@m
        code=m.tobytes()
        if code not in products:
            products[code]=[m/(4**8),0]
        products[code][1]+=1
    counts=Counter()
    hits=Counter()
    for mat,freq in products.values():
        X=points@projection(mat)
        counts[len(ring_counts(X))]+=freq
        h=map_counts(mat)
        hits[sum(h[j][(j+1)%3] for j in range(3))]+=freq
    assert sum(counts.values())==40320 and counts[1]==0 and hits[24]==0
    results.update(distinct_products=len(products),orders_by_number_of_selected_radii=dict(sorted(counts.items())),
                   orders_by_number_of_correct_directed_hits=dict(sorted(hits.items())))
    return results

def alternative():
    """Reviewer construction, independent of the paper's Coxeter projection."""
    # Row action e_i -> e_{sigma(i)}. Check all signs, both blocks and all matchings.
    D=I[[0,2,3,1,4,6,7,5],:]
    assert D**3==I and rows(roots*D)==rows(roots)
    assert all(rows(stack(O[k])*D)==rows(stack(O[(k+1)%3])) for k in range(3))
    assert (D-I).nullspace() and (D-I).rank()==4
    # Independent plane for each octet. Use the 4 printed positive pairs in order.
    local=[]
    for k,g in enumerate(O):
        F=stack(g[::2])/sp.sqrt(2)
        assert F*F.T==sp.eye(4)
        angles=sp.Matrix([[sp.cos(j*sp.pi/4),sp.sin(j*sp.pi/4)] for j in range(4)])
        q=F.T*angles/sp.sqrt(2)
        assert q.T*q==sp.eye(2)
        assert stack(g[::2])*q==angles
        assert stack(g[1::2])*q==-angles
        if k:
            assert D*q==local[-1]
        local.append(q)
    assert D*local[0]==local[-1]
    assert len({tuple(q*q.T) for q in local})==3
    triples=[]
    for v in O[0]:
        tri=[v,v*D,v*D**2]
        triples.append([names[selected.index(r)] for r in tri])
        T=stack(tri)
        assert T*T.T==sp.eye(3)+sp.ones(3)
        assert (T.T*sp.ones(3,1)).norm()**2==12
        H=sp.eye(3)-sp.ones(3)/3
        assert (H*T)*(H*T).T==H
    assert len({x for line in triples for x in line})==24
    axes=[]
    W=sp.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    for offset in (0,4):
        block=E[offset:offset+4]
        m=sum(block,sp.zeros(1,8))/2
        L=stack([block[0]+v-m for v in block[1:]])
        assert L*L.T==sp.eye(3) and m*L.T==sp.zeros(1,3)
        assert L*D==L[[1,2,0],:]
        # Coordinates of the centered tetrahedron. Its 6 midpoints are +/- the axes.
        V=stack([2*v-m for v in block])
        assert V*V.T==4*sp.eye(4)-sp.ones(4) and V*L.T==W
        edges=stack([a+b for a,b in combinations(block,2)])
        assert rows(edges*L.T)==rows(sp.eye(3).col_join(-sp.eye(3)))
        assert all((V[i,:]+V[j,:])/2==a+b-m
                   for (i,a),(j,b) in combinations(enumerate(block),2))
        assert rows(V*L.T).isdisjoint(rows(-V*L.T))
        axes.append(L)
    x=sp.Matrix([1,-1,0])/sp.sqrt(2)
    y=sp.Matrix([1,1,-2])/sp.sqrt(6)
    u=sp.ones(3,1)/sp.sqrt(3)
    # Only the two transverse columns are needed for eq. 12. Adding u tests a signed lift.
    Q=(axes[0]+axes[1]).T*sp.Matrix.hstack(x,y,u)/sp.sqrt(2)
    assert Q.T*Q==sp.eye(3)
    weights=sp.Matrix([[sp.Rational(1,2),1/sp.sqrt(12)],
                       [-sp.Rational(1,2),1/sp.sqrt(12)],[0,-1/sp.sqrt(3)]])
    Y=S*Q
    assert len(rows(Y))==6
    assert Counter(Y[:,2])==Counter({1/sp.sqrt(6):12,-1/sp.sqrt(6):12})
    for i,group in enumerate(O):
        assert Counter(tuple(r) for r in (stack(group)*Q[:,:2]).tolist())==Counter(
            {tuple(weights[i,:]):4,tuple(-weights[i,:]):4})
    for r in O[0]:
        assert (r+r*D+r*D**2)*Q[:,:2]==sp.zeros(1,2)
    # A second registration: turn the second transverse plane by 45 degrees.
    R45=sp.Matrix([[1,1],[-1,1]])/sp.sqrt(2)
    F=sp.Matrix.hstack(x,y)
    Q2=(axes[0].T*F+axes[1].T*F*R45)/sp.sqrt(2)
    assert sp.simplify(Q2.T*Q2)==sp.eye(2)
    Z=(S*Q2).applyfunc(sp.expand)  # canonical sums of radicals before counting tuples
    assert len(rows(Z))==12
    return dict(permutation="(234)(678)",triples=triples,raw_gram="I + ones(3,3)",
        centered_gram="I - ones(3,3)/3",tetrahedron_coordinates=W.tolist(),
        octet_specific_planes=[q.tolist() for q in local],positive_pair_local_images=angles.tolist(),
        projection_columns=Q.tolist(),weights=weights.tolist(),distinct_images=len(rows(Y)),
        distinct_with_second_plane_turned_45_deg=len(rows(Z)),signed_height_counts=[12,12])

def mixing_and_spin():
    # Sections 12-14, integral angle grid in degrees. Physical phase is not assumed.
    x=np.array([1.,-1,0])/np.sqrt(2)
    y=np.array([1.,1,-2])/np.sqrt(6)
    u=np.ones(3)/np.sqrt(3)
    def pmns(p,d):
        c,s,t=np.cos(p),np.sin(p),np.exp(1j*d)
        U=np.column_stack([c*x+t*s*y,u,-s*x+t*c*y])
        r=abs(U[0,2])**2
        s23=abs(U[1,2])**2/(1-r)
        j=np.imag(U[0,0]*U[1,1]*np.conj(U[0,1]*U[1,0]))
        return U,r,s23,j
    err=[]
    for p,d in product(np.deg2rad(np.arange(0,181,3)),np.deg2rad(np.arange(-180,181,5))):
        U,r,w,j=pmns(p,d)
        reactor=np.sin(p)**2/2+np.cos(p)**2/6-np.sin(2*p)*np.cos(d)/np.sqrt(12)
        err.append([np.max(abs(U.conj().T@U-np.eye(3))),abs(r-reactor),
                    abs(j+np.sin(2*p)*np.sin(d)/(6*np.sqrt(3))),
                    abs(abs(U[0,1])**2/(1-r)-1/(3*(1-r)))])
    assert small(err)
    def sample(p,d):
        U,r,w,j=pmns(*np.deg2rad([p,d]))
        return dict(phi_deg=p,delta_basis_deg=d,sin2_theta13=r,sin2_theta23=w,
                    theta23_deg=np.degrees(np.arcsin(np.sqrt(w))),J=j)
    assert abs(sample(30,0)['sin2_theta13'])<TOL
    # Fix page 22's reactor input, change only the within-plane choice.
    shift=np.degrees(np.arcsin(np.sqrt(1.5*.0222)))
    fixed=[sample(30+q*shift,0) for q in (-1,1)]
    assert small([v['sin2_theta13']-.0222 for v in fixed])
    assert fixed[0]['sin2_theta23']<.5<fixed[1]['sin2_theta23']
    e=(x+1j*y)/np.sqrt(2)
    H=np.outer(e,e)
    Y=np.eye(3)-2*np.outer(y,y)
    assert small([np.trace(H),np.linalg.norm(H@u),np.linalg.norm(Y@H@Y.T-H.conj())])
    assert small((-np.eye(3))@H@(-np.eye(3))-H)
    J=1j*np.column_stack([np.cross(u,v) for v in np.eye(3)])
    assert small(J@H+H@J.T-2*H) and small(J@H.conj()+H.conj()@J.T+2*H.conj())
    return dict(grid_size=len(err),max_errors_unitarity_reactor_negative_J_solar=np.max(err,axis=0).tolist(),
                examples=[sample(0,0),sample(30,0),sample(45,90),sample(45,-90)],
                fixed_reactor=fixed,solar_from_p22=1/(3*(1-.0222)),TT_norm_squared=np.vdot(H,H).real,
                transverse_mirror_error=float(np.linalg.norm(Y@H@Y.T-H.conj())))

def downstream():
    # Equations (13), (15)-(19). Forward cycle on column vectors.
    P=sp.eye(3)[:,[1,2,0]]
    U=sp.diag(sp.I,-sp.I,1)
    assert P.det()==U.det()==1 and P**3==sp.eye(3)
    assert P.trace()==0 and P*P*P.T==P and U*P*U.H!=P
    J=sp.eye(3)[:,[1,0,2]]
    assert J*P*J==P.T and J*P!=P*J
    def orbits(things,advance):
        unseen=list(things)
        paths=[]
        while unseen:
            t=unseen[0]
            line=[]
            while t in unseen:
                unseen.remove(t)
                line.append(t)
                t=advance(t)
            assert t==line[0] and len(line) in (1,3)
            paths.append(line)
        return paths
    mesons={(0,1):"pi+",(1,0):"pi-",(0,2):"K+",(2,0):"K-",(1,2):"K0",(2,1):"Kbar0"}
    mc=orbits(mesons,lambda ij: tuple((k+1)%3 for k in ij))
    dc=orbits(combinations_with_replacement(range(3),3),
              lambda ijk: tuple(sorted((k+1)%3 for k in ijk)))
    # Eq. 25 and section 18.3. Slot permutations on all 27 ordered tensors.
    triples=list(product(range(3),repeat=3))
    sym=sp.zeros(27)
    anti=sp.zeros(27)
    for p in permutations(range(3)):
        perm=sp.eye(27)[:,[triples.index(tuple(t[k] for k in p)) for t in triples]]
        sym+=perm/6
        anti+=perm*sp.eye(3)[:,list(p)].det()/6
    mix=sp.eye(27)-sym-anti
    assert all(A*A==A for A in [sym,anti,mix])
    assert [A.rank() for A in [sym,anti,mix]]==[10,1,16]
    # Equations (33)-(39). Mass order N, Lambda, Sigma, Xi.
    Y=sp.Matrix([1,0,0,-1])
    isospins=sp.Matrix([1,0,2,1])/2
    beta=isospins.applyfunc(lambda i:i*(i+1))-Y.applyfunc(lambda t:t*t)/4
    design=sp.Matrix.hstack(sp.ones(4,1),Y,beta)
    c=sp.Matrix([[2,-3,-1,2]])
    assert design.rank()==3 and c*design==sp.zeros(1,3)
    assert c.dot(Y.applyfunc(lambda t:t*t))==4
    masses=sp.Matrix([938919,1115683,1193154,1318285])/1000
    lhs=(masses[0]+masses[3])/2
    rhs=(3*masses[1]+masses[2])/4
    assert lhs-rhs==c.dot(masses)/4
    return dict(color_counterexample=dict(M=P.tolist(),after_diagonal_SU3=(U*P*U.H).tolist()),
                meson_cycles=[[mesons[t] for t in group] for group in mc],
                symmetric_flavor_cycles=[["".join("uds"[k] for k in t) for t in group] for group in dc],
                projector_ranks=[sym.rank(),anti.rank(),mix.rank()],mass_design=design.tolist(),
                mass_left_null=c.tolist(),GMO_left_MeV=float(lhs),GMO_right_MeV=float(rhs),
                residual_MeV=float(lhs-rhs),relative_percent=float(abs((lhs-rhs)/lhs)*100))

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    assert sha256((HERE/"TriOctagon.pdf").read_bytes()).hexdigest()==SOURCE
    record=dict(source_sha256=SOURCE,python=platform.python_version(),numpy=np.__version__,
                sympy=sp.__version__,tolerance=TOL,seed="no random draws",
                roots=root_check(),control_projections=controls(),reviewer_construction=alternative(),
                mixing_spin=mixing_and_spin(),color_flavor_mass=downstream())
    def encode(v):
        if isinstance(v,sp.Integer):
            return int(v)
        if isinstance(v,sp.Basic):
            return str(v)
        raise TypeError(type(v))
    data=json.dumps(record,indent=2,default=encode,allow_nan=False)+"\n"
    (HERE/"results.json").write_text(data,encoding="utf-8")
    print("Completed all checks. Results include counterexamples to paper claims.")
    print("Control order counts by number of selected rings:",record["control_projections"]["orders_by_number_of_selected_radii"])
    print("Coordinate-cycle triples:",len(record["reviewer_construction"]["triples"]))
    print("PMNS grid:",record["mixing_spin"]["grid_size"])
    print("GMO residual in MeV:",record["color_flavor_mass"]["residual_MeV"])
