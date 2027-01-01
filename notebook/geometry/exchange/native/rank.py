from shoot import *
P=Path(__file__).resolve().parent
omega=np.exp(2j*np.pi/3)
mat=np.array([[1,omega,omega**2],[1,omega**2,omega]]).T/3
def check(z,a,n=80):
    v,k=F(z,stage=True)
    g=gauge(z)
    # native interpolation, exact linear part plus a sampled kick
    inter=v[:,None]*np.exp(1j*k[:,None]*(np.arange(n+1)/n)[None,:,None])
    f=z@mat
    fp=v@mat
    arc=inter@mat
    shifts=np.angle(fp/f)
    part=np.angle(arc[:,1:]/arc[:,:-1]).sum(axis=1)
    stage=round(((shifts+part)[:,0]-(shifts+part)[:,1]).sum()/(2*np.pi))
    gv=g@mat
    dg=np.angle(np.roll(gv,-1,axis=0)/gv)
    chord=round((dg[:,0]-dg[:,1]).sum()/(2*np.pi))
    d=delta(g)
    near=round(np.angle(np.roll(d,-1)/d).sum()/(2*np.pi))
    strobo=round((np.angle(delta(F(z))/delta(z)).sum()-2*a)/(2*np.pi))
    def mindist(x,y):
        t=(-(x.conj()*(y-x)).real/(abs(y-x)**2+1e-300)).clip(0,1)
        return abs(x+t*(y-x)).min()
    return [chord,stage,near,strobo,mindist(f,fp),abs(arc).min(),mindist(gv,np.roll(gv,-1,axis=0)),mindist(z@U,v@U),abs(inter@U).min(),abs(z@U).min(),a,abs(z).max()]
if __name__=='__main__':
 rows=[]
 for name in P.glob('candidates_*.npz'):
    data=np.load(name)
    for i,(z,o) in enumerate(zip(data['z'],data['stats'])):
        d=check(z,o[-1]);h=tuple(w%2 for w in d[:4])
        if any(h):
            rows.append((h,min(d[4:9]),name.name,i,d))
 from collections import Counter
 print(Counter(r[0] for r in rows))
 for h in sorted(set(p[0] for p in rows),reverse=True):
    print(h)
    for _,md,n,i,d in sorted([p for p in rows if p[0]==h],reverse=True)[:3]:
        print(n,i,np.round(d,6))
