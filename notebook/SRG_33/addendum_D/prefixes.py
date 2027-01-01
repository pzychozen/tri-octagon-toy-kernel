"""Recheck the first impossible common-similarity prefixes on a local replay.

The floating solver only proposes completions. A failure is inconclusive.
Requires six_readings.py and the 8 separately held .npz arrays.
Only aggregate bounds and counts are printed. Nothing is trained or updated.
"""
from argparse import ArgumentParser
from json import loads
from pathlib import Path

import numpy as np
from scipy.linalg import orth
from scipy.optimize import minimize

from six_readings import W, SCALE, check, inner, read, target

Q=10**25
W5=(320,-1231,1822,-1229,319)
W4=(-26561,87429,-100000,40622)
M=((4745097,-13956808,13787475,-4598745),
   (-13956808,41435918,-41348865,13953688),
   (13787475,-41348865,41722664,-14264461),
   (-4598745,13953688,-14264461,4953353))

def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j,x in enumerate(A[0]))

def positive(A):
    n=len(A)
    check(all(A[i][j]==A[j][i] for i in range(n) for j in range(n)))
    check(all(det([r[:k] for r in A[:k]])>0 for k in range(1,n+1)))

def proposal(c,t):
    # T=L L^t. Seek a symmetric contraction Z for which diag(L Z L^t)=c.
    n=len(c)
    T=np.array([[t[abs(i-j)]/Q for j in range(n)] for i in range(n)])
    L=np.linalg.cholesky(T)
    a=np.array([v/SCALE for v in c])
    I,J=np.triu_indices(n,k=1)
    B=np.zeros((len(I),n,n))
    B[np.arange(len(I)),I,J]=1
    B+=B.transpose(0,2,1)
    for X in B:
        for i in range(n):
            X[i,i]=-(L[i]@X@L[i])/L[i,i]**2
    U=orth(B.reshape(len(I),n*n).T).T.reshape(-1,n,n)
    H=(L[:,:,None]*L[:,None,:]).reshape(n,-1)
    z0=np.linalg.lstsq(H,a,rcond=None)[0].reshape(n,n)
    def matrix(v):
        return z0+(v[:,None,None]*U).sum(axis=0)
    def objective(v):
        eig,V=np.linalg.eigh(matrix(v))
        j=np.argmax(abs(eig))
        return abs(eig[j]),(V[:,j]@U@V[:,j])*np.sign(eig[j])
    init=minimize(objective,np.zeros(len(U)),jac=True,method="BFGS",
                  options=dict(maxiter=5000,gtol=1.e-13))
    def constraints(z):
        eig,V=np.linalg.eigh(matrix(z[:-1]))
        J=np.stack([V[:,i]@U@V[:,i] for i in range(n)])
        return (np.r_[z[-1]-eig,z[-1]+eig],np.column_stack([np.vstack([-J,J]),np.ones(2*n)]))
    res=minimize(lambda z:z[-1],np.r_[init.x,init.fun],method="SLSQP",
                 constraints=[dict(type='ineq',fun=lambda z:constraints(z)[0],
                                   jac=lambda z:constraints(z)[1])],
                 options=dict(maxiter=2000,ftol=1.e-10))
    v=res.x[:-1] if min(constraints(res.x)[0])>-1.e-7 and res.fun<init.fun else init.x
    Z=matrix(v)
    Z+=np.linalg.lstsq(H,a-(L@Z@L.T).diagonal(),rcond=None)[0].reshape(n,n)
    return L@Z@L.T

def feasible(c,t):
    A=proposal(c,t)
    n=len(c)
    # Actual diagonal c is known to < 2 units of 1/Q. The freely
    # chosen off-diagonals are exact integer multiples of 1/Q.
    S=[[c[i]*Q//SCALE if i==j else int(A[min(i,j),max(i,j)]*Q)
        for j in range(n)] for i in range(n)]
    # Each entry of Q(T ± S_true) differs from its centre by <4.
    # Subtract 4n on every diagonal to dominate the uncertainty.
    for sign in (-1,1):
        positive([[t[abs(i-j)]+sign*S[i][j]-(4*n if i==j else 0)
                   for j in range(n)] for i in range(n)])

def dual(c,n,t,h):
    w={4:W4,5:W5,6:W}[n]
    lo=abs(sum(a*b for a,b in zip(w,c)))-sum(map(abs,w))
    check(lo>0)
    if n==4:
        for sign in (-1,1):
            positive([[M[i][j]+(sign*w[i] if i==j else 0) for j in range(n)]
                       for i in range(n)])
        up=sum(M[i][j]*t[abs(i-j)]+2*abs(M[i][j]) for i in range(n) for j in range(n))
        check(lo*Q>up*SCALE)
    else:
        cap=n*sum(max(a*b*v*v for v in h[abs(i-j)]) for i,a in enumerate(w)
                  for j,b in enumerate(w))
        check(lo**2*h[0][0]**2 > cap*SCALE**2)

def replay(path,base):
    target(path)
    h=[tuple(map(int,p)) for p in loads(path.read_bytes())['binary_c_endpoint_numerators'][:6]]
    h[0]=tuple(2*v for v in h[0])
    t=[x*Q//h[0][1] for x,y in h]
    check(all((r+2)*h[0][0]>y*Q for r,(x,y) in zip(t,h)))
    check(Q<SCALE)
    labels=[(r,d) for r in ('1','2') for d in ('0','1')]
    counts=[]
    for (r,d),n in zip(labels,(5,5,4,6)):
        X,Y=(read(base/f'raw{r}{s}{d}.npz') for s in ('0','1'))
        c=[inner(x,y) for x,y in zip(X,Y)]
        feasible(c[:n-1],t)
        dual(c[:n],n,t,h)
        counts.append(n)
    print('First impossible uniform prefix length',max(counts))
    print('First impossible lengths for the four pairs',*counts)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('enclosures',type=Path)
    p.add_argument('--trace',type=Path,required=True)
    args=p.parse_args()
    replay(args.enclosures,args.trace)
