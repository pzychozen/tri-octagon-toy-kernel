"""Floating point screening. Any exceptional candidate requires interval replay."""
from shoot import *
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclose import prepare,ctx
ctx.prec=400
u,b1,b2,box,_,_=prepare(400)
u,v,w=[np.array(list(map(float,r))) for r in (u,b1,b2)]
lo,hi=np.array([list(map(float,r)) for r in box]).T
def times(x):
    size=len(x)
    res=np.full((size,2),-1)
    idx=np.arange(size)
    for n in range(700):
        if not len(idx):return res
        r=x@u
        z=x*(r.conj()/abs(r))[:,None]
        k=np.concatenate([z.real-u,(z.imag@v)[:,None],(z.imag@w)[:,None]],axis=1)
        for j in [0,1]:
            ok=((lo<k)&(k<hi)).all(axis=1)&(res[idx,j]==-1)
            res[idx[ok],j]=n
            k[:,3:]*=-1
        mask=(res[idx]<0).any(axis=1)
        x=F(x[mask]);idx=idx[mask]
    return res
def run():
    F0=np.array([1,np.exp(-2j*np.pi/3),np.exp(2j*np.pi/3)])
    for raw in [False,True]:
        d=2**17
        D=[]
        for j in range(16):
            t=np.arange(1+2*j*(d//16),2*(j+1)*(d//16),2)/d-1
            x=F0+F0[1]*t[:,None]/2
            if not raw:x/=(1+t[:,None]**2/4)**.5
            visits=times(x)
            gap=visits[:,1]-visits[:,0]
            bad=(abs(gap)!=1)|(visits.min(axis=1)<0)
            if bad.any():print('exceptions',int(raw),list(zip(np.rint(t[bad]*d).astype(int).tolist()[:20],visits[bad].tolist()[:20])),flush=True)
            D.extend(gap.tolist())
        print('raw',raw,len(D),np.unique(D,return_counts=True),flush=True)
if __name__=='__main__':run()
