"""Paper 02: internal checks on the November 1, 2025 D24 manuscript.
Run python TriOctagon_02_Checks.py with NumPy. No network, project code or
unstated tilting rule. All angular arguments in the functions are radians.
"""
from math import cos, sin, sqrt, pi
from itertools import product
import numpy as np

# Conditional indexing of Fig. 1. Use the same phase origin, direction and
# 45-degree within-octagon step, allowing offsets 0, 120, 240 degrees.
nodes = {(3*j + 8*b) % 24: ("ABC"[b], j) for b in range(3) for j in range(8)}
assert len(nodes) == 24
for k, (octet, j) in nodes.items():
    assert nodes[(k+3)%24] == (octet, (j+1)%8)
    assert nodes[(k+8)%24] == ("BCA"["ABC".index(octet)], j)
print("Angular index, label, within-octagon index (one convention)")
for k in range(24):
    print(k*15, *nodes[k])
actions = {tuple((d*k+b)%24 for k in range(24)) for d in (1,-1) for b in range(24)}
assert len(actions)==48
print("Distinct rotations and reflections:",len(actions))
# Section 7.2 scalar equation only. At theta=pi/2, solve on all 24 nodes.
solutions = [15*k for k in range(24)
             if abs(np.exp(-1j*k*pi/12)-np.exp(1j*k*pi/12-1j*pi)) < 1e-12]
assert solutions == [90,270]
print("Solutions in degrees:",solutions)

# Choose the explicit real frame on Paper 01, p.20. The word 'orthonormal'
# in Paper 02 implies x dot y = 0, unlike the printed 1 on pp.5 and 21.
u = np.ones(3)/sqrt(3)
x = np.array([1.,-1.,0.])/sqrt(2)
y = np.array([1.,1.,-2.])/sqrt(6)
ep,em = (x+1j*y)/sqrt(2),(x-1j*y)/sqrt(2)
assert np.allclose(np.stack((u,x,y))@np.stack((u,x,y)).T,np.eye(3))

def cols(eps,psi,phi,t,appendix=False):
    v2 = cos(eps)*u+sin(eps)*(cos(psi)*x+sin(psi)*y)
    p,m = ep,np.exp(-1j*t)*em
    if appendix:
        p,m = cos(psi)*p+sin(psi)*m,-sin(psi)*p+cos(psi)*m
    return np.column_stack((cos(phi)*p+sin(phi)*m,v2,-sin(phi)*p+cos(phi)*m))

def charged(alpha,phase):
    a,b = cos(alpha),sin(alpha)*np.exp(-1j*phase)
    return np.array([[a,-b,0],[np.conj(b),a,0],[0,0,1]])

def quartet(U):
    return (U[0,0]*U[1,1]*np.conj(U[0,1]*U[1,0])).imag

def errors():
    """Return largest absolute discrepancies against analytic identities."""
    values = dict(gram=0.,overlap=0.,shift=0.,sign=0.,charged=0.,reactor=0.,quartet=0.)
    def record(name,err):
        values[name]=max(values[name],float(np.max(np.abs(err))))
    count=0
    for eps,psi,phi,t in product([-.15,-.05,0.,.05,.15],
                                  np.arange(8)*pi/4,[0.,.17,pi/4],np.arange(24)*pi/12):
        for appendix in (False,True):
            count+=1
            U=cols(eps,psi,phi,t,appendix)
            g=U.conj().T@U
            record('gram',np.linalg.norm(g-np.eye(3),'fro')-sqrt(2)*abs(sin(eps)))
            record('overlap',abs(g[0,1])**2+abs(g[2,1])**2-sin(eps)**2)
            f=phi+psi if appendix else phi
            record('shift',U-cols(eps,psi,f,t))
            alt=cols(-eps,psi+pi,phi,t,appendix)
            record('sign',alt-(U@np.diag([-1,1,-1]) if appendix else U))
            W=charged(.8*pi/180,.3)@U
            record('charged',W.conj().T@W-g)
            record('reactor',abs(U[0,2])**2-(1-sin(2*f)*cos(t+pi/3))/3)
            if eps==0:
                record('quartet',quartet(U)+cos(2*f)/(6*sqrt(3)))
    assert max(values.values())<1e-12
    return count,values

if __name__=='__main__':
    count,values=errors()
    print("Matrix evaluations:",count)
    print("Max absolute discrepancies against derived identities:",values)
    for eps in (0,.05,.10,.15):
        print("Tilt, squared overlap, Frobenius error:", eps,sin(eps)**2,sqrt(2)*abs(sin(eps)))
    U=cols(0,0,0,pi/2)
    print("At eps=psi=phi=0, phase pi/2: reactor, quartet",abs(U[0,2])**2,quartet(U))
    U=cols(0,0,pi/4,pi/2)
    A=cols(0,pi/4,0,pi/2,True)
    assert np.allclose(A,U)
    # At zero tilt, h+ at psi=pi/4 satisfies conjugate(h+)=i h+ for t=pi/2.
    assert np.allclose(A[:,0].conj(),1j*A[:,0])
    # Eq. (11), local |dE/dPhi|, using the paper's numbers only.
    E=2.5
    K=1.27*2.44e-3*1300
    d=pi/12
    print("Spacing (GeV), local magnitude:",d*E**2/K)
    print("Signed change for +15 degrees (GeV):",K/(K/E+d)-E)
