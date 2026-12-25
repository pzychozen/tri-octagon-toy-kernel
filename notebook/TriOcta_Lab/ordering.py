"""Passive settling observations. No step, seed generation or run writes."""
from functools import lru_cache
import gzip
import json
from pathlib import Path
import numpy as np
from numpy.lib.stride_tricks import sliding_window_view as windows

DATA=Path(__file__).resolve().parent/'data'/'ordering'
CHANNELS=('J','C','M','Z')
METHODS=('v5','centered','hold','suffix')

@lru_cache(maxsize=1)
def atlas():
    return json.loads(gzip.decompress((DATA/'atlas.json.gz').read_bytes()))

@lru_cache(maxsize=1)
def controls():
    with np.load(DATA/'controls.npz',allow_pickle=False) as f:
        a=f['channels']
    a.flags.writeable=False
    return a

def integer(value,low,high):
    if type(value) is not int or not low<=value<=high:
        raise ValueError(f"Choose an integer from {low} to {high}.")
    return value

def number(value,low,high):
    if type(value) not in (int,float) or not low<=value<=high:
        raise ValueError("Parameter outside the available range.")
    return float(value)

@lru_cache(maxsize=2)
def recording(folder):
    p=json.loads((folder/'config.json').read_text(encoding='utf8'))['params']
    with np.load(folder/'history.npz',allow_pickle=False) as h, np.errstate(over='ignore',invalid='ignore'):
        # Match definitions.compute_jeff_series scalar multiplication order.
        prod=np.array([v[0]*v[1].conjugate()*v[2] for v in h['Omega']])
        norm=lambda key:np.linalg.norm(h[key],axis=1)
        a=np.array([h['t'],prod.imag,prod.real,abs(p['z_beta'])*norm('Z_chiral'),
                    abs(p['z_alpha'])*norm('Z_macro'),norm('Z_vec')])
        finite=np.isfinite(a).all(axis=0)&np.isfinite(h['kappa'])&np.isfinite(h['Omega']).all(axis=1)
    bad=np.flatnonzero(~finite)
    if bad.size:a=a[:,:bad[0]]
    a.flags.writeable=False
    return a,p

def settings(d,n):
    method=d.get('method','v5')
    if method not in METHODS:raise ValueError("Unknown detector.")
    # Do not shrink a manually pinned window when the recording is shortened.
    w=min(n,max(20,round(.1*n)))
    L=min(n,max(50,round(.2*n)))
    h=max(5,w//4)
    if d.get('pinned'):
        w=integer(d.get('window'),2,5000)
        h=integer(d.get('hold'),1,50000)
        L=integer(d.get('tail'),1,50000)
    return dict(method=method,window=w,hold=h,tail=L,pinned=bool(d.get('pinned')),
                delta=number(d.get('delta',1e-8),1e-24,1e12),
                angle=number(d.get('angle',0),-180,180),n=n)

def rotate(y,x,angle):
    # Exact axes avoid injecting a small multiple of the other quadrature.
    if angle==0:return y
    if angle==90:return x
    if angle==-90:return -x
    if abs(angle)==180:return -y
    a=np.deg2rad(angle)
    return np.sin(a)*x+np.cos(a)*y

def variance(x,w,centered):
    # Two-pass population variance, chunked to bound peak memory.
    if centered:x=np.pad(x,(w//2,(w-1)//2))
    a=windows(x,w)
    batch=max(1,500000//w)
    return np.concatenate([a[j:j+batch].var(axis=1) for j in range(0,len(a),batch)])

def legacy(x,w):
    k=np.ones(w,dtype=float)/float(w)
    mean=np.convolve(x,k,mode='same')
    return np.maximum(0,np.convolve(x*x,k,mode='same')-mean*mean)

def first(v,h,cut,relative):
    if relative:
        # Historical v5 used range(n-h), equality allowed, mean over the hold.
        if h>=len(v):return None
        candidates=np.flatnonzero(v[:-h]<=cut)
        for i in candidates:
            if np.mean(v[i:i+h])<=cut:return int(i)
        return None
    # Strictly below for h consecutive windows, or for the full remaining suffix.
    if h is None:
        bad=np.flatnonzero(v>=cut)
        i=int(bad[-1])+1 if bad.size else 0
        return i if i<len(v) else None
    stops=np.r_[-1,np.flatnonzero(v>=cut),len(v)]
    good=np.flatnonzero(np.diff(stops)>h)
    return int(stops[good[0]]+1) if good.size else None

def detect(x,s,detail=False):
    n,w,h,L=s['n'],s['window'],s['hold'],s['tail']
    result={};trailing=None;curves=[]
    with np.errstate(over='ignore',invalid='ignore',under='ignore'):
        for mode in METHODS:
            rel=mode in ('v5','centered')
            start=0 if rel else w-1
            reason=None;event=confirm=cut=None;v=None
            if n<w or (rel and n<L) or (mode!='suffix' and (n<=h if rel else n-start<h)):
                reason='short'
            else:
                if mode=='v5':v=legacy(x,w)
                elif mode=='centered':v=variance(x,w,True)
                else:
                    if trailing is None:trailing=variance(x,w,False)
                    v=trailing
                cut=float(2*np.median(v[-L:])+1e-20) if rel else s['delta']
                if not np.isfinite(v).all() or not np.isfinite(cut):
                    reason='overflow';cut=None;v=None
                else:
                    i=first(v,None if mode=='suffix' else h,cut,rel)
                    if i is None:reason='unsettled'
                    else:
                        event=i+start
                        confirm=event+h-1 if mode=='hold' else n-1
            result[mode]=dict(event=event,confirm=confirm,cut=cut,reason=reason)
            if detail and mode==s['method']:
                curves=[None]*n if v is None else [None]*start+v.tolist()
    return result,curves

def analyze(a,s,detail=True):
    n=s['n']
    t,y,x,c,m,z=a[:,:n]
    signals=dict(J=rotate(y,x,s['angle']),C=c,M=m,Z=z)
    out={mode:{} for mode in METHODS}
    curves={}
    for k,signal in signals.items():
        r,curves[k]=detect(signal,s,detail)
        for mode in METHODS:out[mode][k]=r[mode]
    for mode,items in out.items():
        j=items['J']['event'];zt=items['Z']['event']
        items['delay']=None if j is None or zt is None else float(t[j]-t[zt])
    if not detail:return out
    return dict(settings=s,results=out,curves=curves,
                signals={k:v.tolist() for k,v in dict(**signals,t=t,imag=y,real=x).items()})

def query(runs,d):
    name=d.get('source')
    if name=='control':
        i=integer(d.get('control',0),0,71)
        a=controls()[i]
        meta=dict(source=name,control=i,seed=i%8+1,g=(.1,.15,.2)[i//24],eps=.02,
                  k3_scale=(.8,1.,1.2)[i//8%3],z_alpha=1.,z_beta=.5,dt=.05,steps=600)
    else:
        if name=='january':
            from probe import channels
            a,p=channels()
        else:
            import re
            from observations import source
            if not isinstance(name,str) or not re.fullmatch(r'\d{8}-\d{6}-[0-9a-f]{6}',name):
                raise ValueError('Select a shared recording.')
            a,p=recording(source(runs,name))
        meta=dict(source=name,**{k:p[k] for k in ('seed','g','eps','k3_scale','z_alpha','z_beta','dt','steps')})
    if a.shape[1]<2:raise ValueError("This recording has fewer than two usable samples. Choose a notebook control.")
    n=integer(d.get('n') or (300 if name=='control' else a.shape[1]),2,a.shape[1])
    s=settings(d,n)
    out=analyze(a,s)
    out.update(meta=dict(meta,available=a.shape[1]))
    if name=='control' and d.get('cohort'):
        out['cohort']=[analyze(row,s,False) for row in controls()]
    return out
