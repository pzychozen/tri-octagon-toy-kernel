"""Search only. No claim until validated by interval bounds."""
import numpy as np
import sys
from pathlib import Path
K=np.array([1.,1.2208964704604097,6.35310346037241])
L=.37247639460421356
rng=np.random.default_rng(318273)
def asmat(z):return np.concatenate([z.real,z.imag],axis=-2)
def asvec(z):return np.concatenate([z.real,z.imag],axis=-1)
e=np.c_[np.eye(3),1j*np.eye(3)]
def F(z,jac=False,stage=False):
    f=.4+(K-abs(z)**2)*.05
    v=z*f+z.sum(axis=-1,keepdims=True)*.2
    c=(v/abs(v))**3
    circ=c.conj()[...,None]*c[...,None,:]
    kick=L*circ.imag.sum(axis=-1)
    spin=np.exp(1j*kick)
    if stage:return v,kick
    if not jac:return v*spin
    dv=f[...,None]*e-z[...,None]*(z.conj()[...,None]*e).real*.1+.2*e.sum(axis=0)
    phase=(dv/v[...,None]).imag
    dk=3*L*(circ.real@phase-circ.real.sum(axis=-1,keepdims=True)*phase)
    return v*spin,asmat(spin[...,None]*(dv+1j*v[...,None]*dk))

def solve(n,N,it=40,mode=0):
    if mode==0:
        rad=rng.uniform(.01,2.6,(N,3))
        rad=np.where(rng.random((N,3))<.55,rng.uniform(5,6,(N,3)),rad)
        z=rad*np.exp(1j*rng.random((N,3))*6.28)
    elif mode==1:
        z=(rng.uniform(5.3,6.,(N,3)))*np.exp(1j*rng.uniform(0,6.28,(N,3)))
    else:z=rng.uniform(0,2.45,(N,3))*np.exp(1j*rng.uniform(0,6.28,(N,3)))
    path=[z]
    for _ in range(n-1):
        zz=F(path[-1])
        if mode!=2:
            zz=zz/abs(zz)*np.where(rad>4,rad,np.clip(abs(zz),.1,2.3)) if mode==0 else zz/abs(zz)*abs(z)
        path.append(zz)
    x=np.stack(path,axis=1)
    a=np.angle((F(x[:,-1])*x[:,0].conj()).sum(axis=1))
    sols=[]
    for itn in range(it):
        if not len(x):break
        y,J=F(x,True)
        r=y-np.roll(x,-1,axis=1)
        s=np.exp(1j*a)[:,None]
        first=x[:,0]
        r[:,-1]=y[:,-1]-s*first
        norm=np.max(abs(r),axis=(1,2))
        ok=norm<1e-9
        if ok.any():
            sols.extend(list(zip(x[ok],a[ok])))
        keep=(~ok)&(norm < 20)&(np.max(abs(x),axis=(1,2))>.04)
        r,J,x,a,s,first=[w[keep] for w in (r,J,x,a,s,first)]
        b=asvec(r)[...,None]
        B=np.zeros((len(x),7,7))
        A=J[:,0]; y=b[:,0]
        for j in range(1,n):
            A=J[:,j]@A
            y=J[:,j]@y+b[:,j]
        B[:,:6,:6]=A-asmat(s[...,None]*e)
        B[:,:6,6]=asvec(-1j*s*first)
        B[:,6,:6]=asvec(1j*first)
        try:sol=np.linalg.solve(B,-np.concatenate([y,np.zeros((len(x),1,1))],axis=1))
        except np.linalg.LinAlgError:break
        d=sol[:,:6];da=sol[:,6,0]
        steps=[d]
        for j in range(n-1):steps.append(J[:,j]@steps[-1]+b[:,j])
        dirs=np.stack(steps,axis=1)[...,0]
        dx=dirs[:,:,:3]+1j*dirs[:,:,3:]
        lr=np.minimum(1.,1.5/np.maximum(np.max(abs(dx),axis=(1,2)),abs(da)))
        x=x+lr[:,None,None]*dx
        a=a+lr*da
    return sols

def delta(z):return z.mean(axis=-1)**2-(z*z).mean(axis=-1)
def winding(z):
    d=delta(z)
    return round(np.angle(d[1:]*d[:-1].conj()).sum()/2/np.pi),abs(d).min()
U=np.array([1.55,1.57,2.09])
def gauge(z):return z*np.exp(-1j*np.angle(z@U))[...,None]
def diag(z,a):
    N=len(z); angle=np.angle(np.exp(1j*a))
    if np.max(abs(z))<.01:return None
    t=np.arange(60)[None,:,None]/60
    v,k=F(z,stage=True)
    yr=F(z)
    if np.max(abs(yr[-1]-np.exp(1j*a)*z[0]))>1e-8:return
    g=gauge(z)
    if np.min(np.max(abs(g[1:]-g[0]),axis=-1))<1e-4:return
    line=(g[:,None]*(1-t)+np.roll(g,-1,axis=0)[:,None]*t).reshape(-1,3)
    steps=np.concatenate([z[:,None]*(1-t)+v[:,None]*t,v[:,None]*np.exp(1j*k[:,None]*t)],axis=1).reshape(-1,3)
    full=abs(angle)<1e-6
    if full:
        line=(z[:,None]*(1-t)+yr[:,None]*t).reshape(-1,3)
        if np.min(np.max(abs(z[1:]-z[0]),axis=-1))<1e-4:return
    else:steps=gauge(steps)
    q,d=winding(np.r_[line,line[:1]])
    r,f=winding(np.r_[steps,steps[:1]])
    h,m=winding(np.r_[line[::60],line[:1]])
    return q,r,h,d,f,m,angle
if __name__=='__main__':
 P=Path(__file__).resolve().parent
 n,N,mode=map(int,sys.argv[1:4])
 seen=set();stats={};pts=[]
 for j in range(4):
    sols=solve(n,N,mode=mode)
    for z,a in sols:
        key=tuple(np.round(np.r_[abs(z[0]),np.cos(a)],4))
        if key in seen:continue
        seen.add(key)
        o=diag(z,a)
        if o is None: continue
        q,r,h,d,f,m,A=o
        summary=(abs(q)%2,abs(r)%2,abs(h)%2,abs(A)<1e-6)
        stats[summary]=stats.get(summary,0)+1
        pts.append((z,o))
        if stats[summary]==1:print('sample',o,flush=True)
    print(n,mode,j,len(sols),len(seen),stats,flush=True)
    if pts:np.savez(P/f'candidates_{n}_{mode}.npz',z=np.array([p[0] for p in pts]),stats=np.array([p[1] for p in pts]))
