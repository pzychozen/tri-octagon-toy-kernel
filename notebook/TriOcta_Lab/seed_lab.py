"""Read-only SRG instruments. No write path into a saved run or the native model."""
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist, squareform
from scipy.signal import detrend

DATA=Path(__file__).resolve().parent/'data'
PHI=(1+np.sqrt(5))/2
TAU=2*np.pi
ORIGIN=np.repeat(np.arange(3),40)

def number(p,key,default,lo,hi):
    v=p.get(key,default)
    if type(v) not in (int,float) or not lo<=v<=hi: raise ValueError(f"Check {key} ({lo} to {hi})")
    return float(v)

def integer(p,key,default,lo,hi):
    v=number(p,key,default,lo,hi)
    if int(v)!=v: raise ValueError("Use an integer for "+key)
    return int(v)

def choice(p,key,options):
    v=p.get(key,options[0])
    if v not in options: raise ValueError("Check "+key)
    return v

def H(t):
    return (2*np.exp(-.5*t)*np.cos(t)+np.exp(-.3*t)*np.sin(t)
            +1.5*np.exp(-.7*t)+np.exp(-.4*t))

def gain(t,amount):
    return 1+amount*H(t)/(4.5+1e-12)

def clip(q,L,eps=1e-9,mode='signed'):
    z=np.log(abs(q)+eps)
    sign=np.sign(q)
    if mode=='paper': z=z*sign
    y=np.exp(np.clip(z,-L,L))
    if mode=='signed': y*=sign
    return y,int(np.sum(z<-L)),int(np.sum(z>L))

@lru_cache(maxsize=1)
def starts():
    with np.load(DATA/'seed_starts.npz',allow_pickle=False) as f:
        out={k:f[k] for k in f.files}
    for v in out.values(): v.flags.writeable=False
    return out

def graph(x,f,width):
    dist=squareform(pdist(x))
    # The source sorts by distance, then reads the selected neighbors in ID order.
    j=np.sort(np.argsort(dist,axis=1)[:,1:6],axis=1)
    d=np.take_along_axis(dist,j,axis=1)
    weights=(1./(d+1e-8))*np.exp(-width*np.log(f[j]/f[:,None])**2)
    total=weights.sum(1,keepdims=True)
    return j,weights/np.where(total<1e-10,1,total),total[:,0]>=1e-10

def move(x,j,b,q,count,noise):
    lap=(x[j]-x[:,None,:]).mean(1)
    x=x+(.05*lap+.15*np.tanh(lap))
    for band in range(count):
        mask=b==band
        if mask.sum()<2: continue
        center=np.average(x[mask],axis=0,weights=abs(q[mask])+1e-8)
        x[mask]+=.02*q[mask,None]*(center-x[mask])
    return x+noise

def split(b):
    # Five calibration and five evaluation members of each origin in every band.
    train=np.zeros(120,bool)
    for g in range(3):
        for band in range(4):
            ix=np.flatnonzero((ORIGIN==g)&(b==band))
            assert len(ix)==10
            train[ix[:5]]=True
    return train

def scores(r,train,ref):
    means=r[train].reshape(3,20).mean(1)
    def measure(centers):
        pred=np.argmin(abs(r[~train,None]-centers),axis=1)
        matrix=np.bincount(3*ORIGIN[~train]+pred,minlength=9).reshape(3,3)
        return np.trace(matrix)/60,matrix
    acc,cm=measure(means)
    frozen,_=measure(ref)
    return acc,frozen,cm

def seeds(p,detail=True):
    idx=integer(p,'case',0,0,11)
    layout=choice(p,'layout',['shuffle','original','center'])
    shuffle=integer(p,'shuffle',38,0,999999)
    strength=number(p,'exchange',1,0,1)
    gate=integer(p,'gate',30,0,300)
    sine=number(p,'sine',.01,0,.03)
    eps=number(p,'breathing',1,0,10)
    inp=starts()
    x,r,b,noise=[inp[k][idx].copy() for k in ('x','r','b','noise')]
    if layout=='center':
        centers=x.reshape(3,40,3).mean(1)
        x-=centers[ORIGIN]-centers.mean(0)
    elif layout=='shuffle':
        # Permute the occupied sites only within the same assigned drive band.
        mix=np.random.default_rng(shuffle)
        for band in range(4):
            ix=np.flatnonzero(b==band)
            x[ix]=x[mix.permutation(ix)]
    f=.244*PHI**(b-2)
    train=split(b)
    ref=r[train].reshape(3,20).mean(1)
    control=r.copy()
    ancestry=np.eye(3)[ORIGIN]
    received=np.zeros(120,int)
    exposure=np.zeros(120)
    rows=[];frames=[]
    cross=flux=clipped=active=0
    W=np.zeros((3,3))
    def record(i,n=0,mass=0,transfer=0,L=9):
        mean=r.reshape(3,40).mean(1)
        acc,frozen,cm=scores(r,train,ref)
        block,block_fixed,_=scores(control,train,ref)
        foreign=1-ancestry[np.arange(120),ORIGIN].mean()
        rows.append([i,*mean,mean.std()/mean.mean(),acc,frozen,block,block_fixed,n,cross,mass,
            transfer,flux,foreign,float(abs(r-control).mean()),L,clipped,active])
        if detail:
            frames.append(dict(x=x.round(7).tolist(),r=r.tolist(),blocked=control.tolist(),
                confusion=cm.tolist(),flow=W.tolist(),received=received.tolist(),
                exposure=exposure.tolist(),foreign=(1-ancestry[np.arange(120),ORIGIN]).tolist()))
    record(0)
    for k in range(300):
        t=k+301
        j,w,ok=graph(x,f,2.)
        assert ok.all()
        other=ORIGIN[j]!=ORIGIN[:,None]
        step=strength if k<gate else 0.
        coeff=.15*w*np.where(other,step,1.)
        weight=np.where(other,coeff,0.)
        received+=np.sum(weight>0,axis=1)
        exposure+=weight.sum(1)
        W=np.bincount((ORIGIN[:,None]*3+ORIGIN[j]).ravel(),weights=weight.ravel(),
                      minlength=9).reshape(3,3)/40
        n=int(other.sum())
        cross+=n
        active+=n if step else 0
        transfer=float(np.mean(abs((weight*(r[j]-r[:,None])).sum(1))))
        flux+=transfer
        ancestry=ancestry+np.sum(coeff[:,:,None]*(ancestry[j]-ancestry[:,None]),axis=1)
        drive=1+sine*np.sin(f*2*np.pi*t)
        def exchange(v,scale):
            # Blocked external weight remains with its receiver, no renormalization.
            incoming=v[j] if scale==1 else np.where(other,v[:,None]+scale*(v[j]-v[:,None]),v[j])
            q=v+.15*((w*incoming).sum(1)-v)
            return (q*drive)*gain(t,.05)
        q=exchange(r,step)
        cq=exchange(control,0.)
        L=9*(1+eps*np.mean(abs(r)))
        control=clip(cq,9*(1+eps*np.mean(abs(control))))[0]
        x=move(x,j,b,q,4,noise[k])
        r,lo,hi=clip(q,L)
        clipped+=lo+hi
        record(k+1,n,float(weight.sum()/120),transfer,L)
    result=dict(columns='pass A B C diversity accuracy frozen blocked blocked_frozen cross_edges cumulative_cross_edges external_weight transfer total_transfer foreign response L clip_count active_edges'.split(),
                rows=rows,frames=frames,bands=b.tolist(),train=train.tolist(),seed=int(inp['seed'][idx]))
    if not detail:
        result.update(final=r,control=control,train=train,b=b,received=received,exposure=exposure,
                      foreign=1-ancestry[np.arange(120),ORIGIN])
    return result

def grid(p):
    n=choice(p,'n',[64,32,128,3])
    if type(n)!=int: raise ValueError('Integer grid expected')
    seed=integer(p,'seed',0,0,999999)
    steps=integer(p,'steps',100,1,400)
    dt=number(p,'dt',.05,0,1)
    a=number(p,'a',1,.2,4)
    b=number(p,'b',.6,.2,4)
    k=number(p,'k',.1,0,2)
    scale=number(p,'scale',1,.1,10)
    lam=number(p,'lam',.5,0,5)
    L=number(p,'L',10,.25,20)
    eps=number(p,'eps',1e-6,1e-12,.1)
    c=choice(p,'constant',['unit','pi','phi','e','tau','sqrt2','ln2'])
    coef=dict(unit=1,pi=np.pi,phi=PHI,e=np.e,tau=TAU,sqrt2=np.sqrt(2),ln2=np.log(2))[c]
    shape=choice(p,'start',['noise','triad','flat','wave'])
    x=np.random.RandomState(seed).randn(n,n)
    if shape=='triad':
        n=3
        x=np.tile([[-.5],[0.],[2.]],(1,3))
    if shape=='flat': x.fill(.5)
    if shape=='wave':
        u=np.arange(n)*TAU/n
        x=np.cos(3*u[:,None]+u)+.5*np.sin(2*u)
    def lap(v):
        def diff(i):return np.roll(v,-1,i)-2*v+np.roll(v,1,i)
        return diff(0)/a**2+diff(1)/b**2
    raw=x.copy()
    modes=('paper','signed')
    images=[]; rows=[];stride=max(1,int(np.ceil(steps/min(100,256000/n**2))))
    def stats(v,old,lo,hi):
        return [v.mean(),v.std(),np.sqrt(np.mean((v-old)**2)),lo/v.size,hi/v.size,
                np.mean(np.sin(coef*v)+.37*np.cos(3*coef*v)),np.min(v),np.max(v)]
    state=[x,x]
    for i in range(steps+1):
        fac=gain((i-1)*dt,lam) if i else 1.
        vals=[i,i*dt,fac]
        for m,mode in enumerate(modes):
            v=state[m]
            if i:
                pre=(v+dt*lap(v)+k*np.tanh(v/scale))*fac
                state[m],lo,hi=clip(pre,L,eps,mode)
                if i==1: raw=pre
            else: lo=hi=0
            vals+=stats(state[m],v,lo,hi)
        rows.append(vals)
        if i%stride==0 or i==steps:
            images.append(dict(at=i,fields=[v.ravel().tolist() for v in state]))
    cols=[m+'_'+s for m in modes for s in 'mean sd rms floor cap fingerprint min max'.split()]
    return dict(columns=['step','time','gain_in']+cols,rows=rows,frames=images,n=n,first=raw.ravel().tolist(),
                diffusion=dt*(1/a**2+1/b**2))


def tower(p):
    # Moving glyphs, ordered like GoldenTowerFieldII, including both mixing terms.
    bands=integer(p,'bands',4,2,8)
    seed=integer(p,'seed',2038,0,999999)
    width=number(p,'width',2,.5,8)
    sine=number(p,'sine',.01,0,.03)
    eta=number(p,'eta',.001,0,.003)
    lam=number(p,'lam',.05,0,.5)
    eps=number(p,'breathing',1,0,10)
    base=number(p,'base',9,.5,10)
    window=integer(p,'window',350,50,550)
    trend=choice(p,'trend',['mean','linear'])
    rng=np.random.RandomState(seed)
    n=80
    x=rng.uniform(-5,5,(n,3))
    r=rng.uniform(0,.3,n)
    freq=np.array([.244*PHI**(k-bands//2) for k in range(bands)])
    b=np.arange(n)%bands
    rng.shuffle(b)
    f=freq[b]
    mix=np.zeros((bands,bands,4+2*bands))
    for i,u in enumerate(freq):
        for j,v in enumerate(freq):
            if abs(u-v)<=.01: continue
            for m,power in enumerate((-2,-1,1,2)):
                mix[i,j,m]=eta*np.exp(-5*(np.log(u/v)-np.log(PHI**power))**2)
            for m,goal in enumerate(freq):
                mix[i,j,4+2*m]=.5*eta*int(abs(u+v-goal)/goal<.2)
                mix[i,j,5+2*m]=.5*eta*int(abs(abs(u-v)-goal)/goal<.2)
    rows=[]
    for t in range(1,601):
        incoming=np.mean(abs(r))
        L=base*(1+eps*incoming)
        j,w,ok=graph(x,f,width)
        q=r+.15*((w*r[j]).sum(1)-r)
        q=q*(1+sine*np.sin(f*2*np.pi*t))
        terms=(mix[b[:,None],b[j]]*r[j,None]).reshape(n,-1)
        q=np.cumsum(np.column_stack([q,terms]),axis=1)[:,-1]
        q=np.where(ok,q,r)*gain(t,lam)
        x=move(x,j,b,q,bands,rng.normal(0,.01/(1+.01*t),x.shape))
        r,lo,hi=clip(q,L)
        changed=int(np.count_nonzero(r!=clip(q,base)[0]))
        vals=(np.bincount(b,weights=abs(r))/np.bincount(b))
        rows.append([t,incoming,L,np.mean(abs(r)),lo,hi,changed,int(sum(vals>.01)),*vals])
    def spectrum(y):
        v=y[-window:]
        v=v-v.mean() if trend=='mean' else detrend(v)
        amps=(abs(np.fft.rfft(v))/len(v)*2)[1:]
        if len(v)%2==0: amps[-1]*=.5  # Nyquist has no paired negative bin.
        return amps
    ar=np.array(rows)
    freqbin=np.fft.rfftfreq(window)[1:]
    sp=np.array([spectrum(ar[:,i]) for i in [2,3,*range(8,8+bands)]])
    return dict(columns=['pass','incoming','L','mean','floor','cap','changed','alive']+['band_'+str(i-bands//2) for i in range(bands)],
                rows=rows,assigned=freq.tolist(),spectra=sp.tolist(),bins=freqbin.tolist())

def share(x):
    power=np.abs(x)**2
    return power/power.sum(axis=-1,keepdims=True)

def axis(p):
    import sims
    from experiment import default_k_triplet, ModelParams, ModelState, TriOctaPhaseLockModel
    seed=integer(p,'seed',24,0,399)
    start=integer(p,'anchor',1899,0,1899)
    g=number(p,'g',.6668,.6,.6675)
    par=dict(sims.BASE,g=.6668,seed=seed,eps=.0002)
    h=sims.history(par)
    o=h['Omega']
    _,_,vel,_,_=sims.measures(h)
    if not np.isfinite(o).all(): raise ValueError("Non-finite SIMS replay")
    k=default_k_triplet("theta_scaled",1.)
    a=o[:-1]
    mean=a.mean(1,keepdims=True)
    transverse=a-mean
    half=mean-transverse
    graph=mean+(1-3*g)*transverse
    prestage=mean+(1-3*.6668)*transverse+.0002*a*(k-abs(a)**2)
    tv=lambda x,y:abs(share(x)-share(y)).sum(-1)/2
    original=o[start:start+101]
    variants={}
    for label,coupling,onsite,phase in [('full',.6668,.0002,.001),('two_thirds',2/3,.0002,.001),
            ('no_graph',0,.0002,.001),('no_kick',.6668,.0002,0),('no_onsite',.6668,0,.001),
            ('isolated',g,0,0),('half_turn',2/3,0,0)]:
        state=ModelState(original[0].copy())
        model=TriOctaPhaseLockModel(ModelParams(g=coupling,eps=onsite,lambda_phase=phase,k_vals=k))
        seq=[state.Omega.copy()]
        for _ in range(100):
            model.phase_lock_step(state)
            seq.append(state.Omega.copy())
        seq=np.array(seq)
        if label=='full' and not np.allclose(original,seq,atol=1e-12,rtol=1e-12):
            raise ValueError("Replay did not match the SIMS configuration")
        variants[label]=dict(shares=share(seq).tolist(),one=float(np.median(tv(seq[1:],seq[:-1]))),
            two=float(np.median(tv(seq[2:],seq[:-2]))),error=float(tv(seq[-1],original[-1])))
    cols='step velocity center I1 I2 I3 next1 next2 next3 graph1 graph2 graph3 half1 half2 half3 change graph_error half_error kick_error'.split()
    arr=np.column_stack([np.arange(1,2000),vel,3*abs(mean[:,0])**2/(abs(a)**2).sum(1),
            share(a),share(o[1:]),share(graph),share(half),tv(a,o[1:]),tv(graph,o[1:]),tv(half,o[1:]),tv(prestage,o[1:])])
    if not np.isfinite(arr).all():raise ValueError("Non-finite readings in this replay")
    return dict(columns=cols,rows=arr.tolist(),variants=variants,g=g,anchor=start,
                omega=np.stack([o.real,o.imag],-1).tolist())

def query(p):
    import csv
    if not isinstance(p,dict):raise ValueError('Choose an instrument')
    view=choice(p,'view',['memory','grid','tower','axis','controls','fingerprint'])
    if view=='fingerprint':
        from probe import january
        from srg_replay import initial,stages
        channel=choice(p,'channel',['gravity','free','positive','negative'])
        if channel in ('gravity','free'):
            col=28 if channel=='gravity' else 10
            frames=january()[1:773,col:col+18].reshape(-1,3,6)
            return dict(angles=np.arctan2(frames[:,:,4],frames[:,:,3]).tolist())
        u=initial('Corridor 0','Positive')
        row=int(channel=='negative')
        angles=[]
        for i in range(36):
            s=stages(u,True)
            if i:
                if not np.all(abs(s[2:4,row])>1e-15): break
                angles.append(np.angle(s[2:4,row]).tolist())
            u=s[-1]
        return dict(angles=angles)
    if view=='controls':
        def read(name):
            with (DATA/(name+'.csv')).open() as f:
                return list(csv.DictReader(f))
        placements=read('placements')
        scrambled={(r['case'],r['shuffle']):r for r in read('origin_control')}
        for row in placements:
            null=scrambled[row['case'],row['shuffle']]
            row.update(scrambled=null['scrambled'],scrambled_frozen=null['scrambled_frozen'])
        return dict(experiment=read('exchange'),merger=read('merger'),separate=read('separate'),
                    placements=placements)
    return dict(memory=seeds,grid=grid,tower=tower,axis=axis)[view](p)
