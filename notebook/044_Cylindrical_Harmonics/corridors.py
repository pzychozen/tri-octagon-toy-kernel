"""Look for compatible 144-bin corridor sets using only lambda_g=0."""
from itertools import combinations
import numpy as np
from review import HERE, ZipFile, rows, save

def series(targets, seeds, start=0):
    # Vectorized over candidate sets, bodies, seeds. No gravity at lambda_g=0.
    rng=[np.random.default_rng(i) for i in range(start,start+seeds)]
    x=np.stack([r.normal(scale=.5,size=(3,2)) for r in rng])
    v=np.stack([r.normal(scale=.1,size=(3,2)) for r in rng])
    x,v=[np.repeat(a[None],len(targets),axis=0) for a in [x,v]]
    angles=np.deg2rad(targets[:,None,None,:])
    for _ in range(800):
        theta=np.arctan2(x[...,1],x[...,0])
        diffs=(theta[...,None]-angles+np.pi)%(2*np.pi)-np.pi
        d=diffs[...,0] if len(targets[0])==1 else np.take_along_axis(diffs,np.abs(diffs).argmin(axis=-1)[...,None],axis=-1)[...,0]
        v+=(-.4*.02*d[...,None])*np.stack([-np.sin(theta),np.cos(theta)],axis=-1)
        x+=v*.02
        yield np.stack([np.rad2deg(np.arctan2(a[...,1],a[...,0])) for a in (x,v)])

def measure(targets,seeds,start=0):
    totals=np.zeros((2,len(targets),seeds))
    hits=totals.copy()
    for theta in series(targets,seeds,start):
        errors=np.abs((theta[...,None]-targets[:,None,None,:]+180)%360-180).min(axis=-1)
        totals+=errors.sum(axis=-1)
        hits+=(errors<=15).sum(axis=-1)
    return hits/2400,totals/2400

def infer(observations,start):
    # At lambda_g=0 each body evolves independently. In intervals where its
    # nearest target never changes, the position distance is a one-target sum.
    # Use those seeds only as proposals. Always validate the actual four-target map.
    centers=1.25+2.5*np.arange(144)
    n=124
    scores=np.zeros((len(centers),n,3))
    for angle in series(centers[:,None],n,start):
        scores+=np.abs((angle[0]-centers[:,None,None]+180)%360-180)
    choices=[]
    for obs in observations:
        counts=np.zeros(len(centers),dtype=int)
        for i in range(n):
            a,b,c=scores[:,i].T/2400
            gap=obs[1,0,i]-a[:,None]-b[None,:]
            order=c.argsort()
            sorted_c=c[order]
            j=np.minimum(143,np.searchsorted(sorted_c,gap-1e-10))
            u,v=np.where(np.abs(sorted_c[j]-gap)<1e-10)
            if len(u)==1:
                counts[np.unique([u[0],v[0],order[j[u[0],v[0]]]])]+=1
        best=np.flatnonzero(counts)
        print('One-target candidate votes',list(zip(centers[best].tolist(),counts[best].tolist())))
        if len(best)>=4:choices.append(sorted(centers[counts.argsort()[-4:]]))
        if len(best)==3:
            choices.extend(sorted([*centers[best],t]) for t in centers if t not in centers[best])
    return choices

def main():
    known={}
    with ZipFile(HERE/'originals'/'geometry_coupling_test_v2_fixed.zip') as z:
        for f in z.namelist():
            if not f.endswith('/trinity_per_seed.csv'): continue
            tag=f.split('_n')[1].split('_')
            h=float(f.split('_h0')[1][:2])/100
            n=int(tag[0])
            start=0 if '_s0_199_' in f else 200
            arr=known.setdefault((h,n,start),np.full((2,2,200),np.nan))
            for r in rows(z,f):
                if float(r['lambda_g'])!=0:continue
                arr[:,int(r['sample']=='heading'),int(r['seed'])-start]=float(r['lock_frac']),float(r['mean_dist_deg'])
    # Four of the eight bins in one orbit under quarter-turns and reflections.
    targets=np.array([q for t in 1.25+2.5*np.arange(18)
        for q in combinations(sorted([(90*k+s*t)%360 for k in range(4) for s in (-1,1)]),4)])
    coarse={s:np.stack(measure(targets,2,s)) for s in (0,200)}
    extra=[]
    for start in (0,200):
        nonmatching=[obs for k,obs in known.items() if k[2]==start and
            abs(obs[:,:,None,:2]-coarse[start]).max(axis=(0,1,3)).min()>1e-7]
        extra.extend(infer(nonmatching,start))
    if extra:
        extra=np.unique(extra,axis=0)
        targets=np.vstack([targets,extra])
        for s in coarse:coarse[s]=np.concatenate([coarse[s],np.stack(measure(extra,2,s))],axis=2)
    seen={}
    records=[]
    for k,observed in sorted(known.items()):
        s=k[2]
        errors=abs(observed[:,:,None,:2]-coarse[s]).max(axis=(0,3))
        for m,mode in enumerate(('position','heading')):
            ok=False
            for idx in np.where(errors[m]<1e-7)[0]:
                if idx not in seen:seen[idx]=np.stack(measure(targets[[idx]],400))[:,:,0,:]
                err=abs(observed[:,m]-seen[idx][:,m,s:s+200])
                if err.max()>1e-7:continue
                gaps=np.diff(np.r_[targets[idx],targets[idx,0]+360])
                coverage=np.minimum(gaps,30).sum()/360
                records.append(dict(height=k[0],n=k[1],first_seed=s,mode=mode,
                    peaks_deg=' '.join(map(str,targets[idx])),uniform_coverage=coverage,
                    max_lock_error=err[0].max(),max_distance_error=err[1].max()))
                print(k,mode,targets[idx])
                ok=True
                break
            if not ok:print(k,mode,'unresolved')
    if records:save('compatible_targets.csv',records)

if __name__=='__main__': main()
