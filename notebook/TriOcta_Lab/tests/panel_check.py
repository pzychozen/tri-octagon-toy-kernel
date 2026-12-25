"""Cross-check the existing optics, historical SRG detector and high precision return."""
from pathlib import Path
import os, sys, json, gzip, csv
import numpy as np
import mpmath as mp

os.environ["MPLBACKEND"]="Agg"
lab=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(lab))
from observations import fields
from srg_replay import DETECTOR, F0
folder=lab.parent/'042_Portal_Geometry'/'gated_pair'/'panels'
mp.mp.dps=55
M=mp.mpf
phi=(1+mp.sqrt(5))/2
target=mp.log(phi)
omega=mp.expj(2*mp.pi/3)
def state(s):
    assert s['m']==0
    return [mp.mpc(a,b) for a,b in zip(s['x'],s['y'])],M(s['h']),M(s['v']),s['counter']
def step(s,rho=None):
    z,h,v,t=s
    g=0 if rho is None else M('.03')*mp.exp(-2*(h-target)**2)*(rho-M('.5'))
    direction=mp.sign(sum(a/abs(a) for a in z))
    w=[a+M('.05')*a*(k*(1+g)-abs(a)**2)+M('.2')*(sum(z)-3*a)+M('.001')*(abs(a)*direction-a)
       for a,k in zip(z,[1,M('1.08'),M('1.24')])]
    t=(t+1)%12
    n=mp.sqrt(sum(abs(a)**2 for a in w))
    drive=n/(1+n)/phi*mp.cos(3*(t*mp.pi/6-M('.244')))
    v=M('.8')*v+M('.05')*drive-(M('.3') if rho is None else M('.4'))*(h-target)
    return w,h+v,v,t
def precise(r):
    src=list(map(state,r['outer']))
    dest=list(map(state,r['reset']))
    for j in range(7):
        q=abs(sum(src[0][0])+omega*sum(src[1][0]))/3
        dest=[step(s,q/(1+q)) for s in dest]
        src=[step(s) for s in src]
    for j in range(256):
        dest=[step(s) for s in dest]
    return mp.arg(sum(dest[0][0])*mp.conj(sum(dest[1][0])))
audit=[]
for clock in ['sync','ind']:
    with gzip.open(folder/(clock+'.jsonl.gz'),'rt',encoding='utf8') as f:
        data=list(map(json.loads,f))
    assert len(data)==7680
    x=np.array([[np.array(q['x'])+1j*np.array(q['y']) for q in r['outer']] for r in data])
    a,b=(x@F0).T
    row=np.column_stack((a,b,np.zeros_like(a)))
    expected=np.array([r['P'] for r in data])
    tetra=fields(row,1)[0]
    old=np.column_stack((fields(row,0)[0][:,0],tetra[:,1],tetra[:,0]))
    srg=abs(row@DETECTOR)**2
    err1=float(np.max(abs(old-expected)))
    err2=float(np.max(abs(srg[:,[0,2,1]]-expected)))
    assert max(err1,err2)<1e-13
    with gzip.open(folder/(clock+'_trials.csv.gz'),'rt',encoding='utf8') as f:
        trial={(int(r['pair']),int(r['sign'])):float(r['plus256']) for r in csv.DictReader(f)
               if r['mode']=='p1' and r['probe']=='clean'}
    high={}
    for r in data:
        if r['wait']==4096 and r['i'] in (410,751,991,1195):
            key=r['i'],r['sign']
            high[key]=precise(r)
    tested=[]
    for i in (410,751,991,1195):
        gap=high[i,1]-high[i,-1]
        residual=abs(float(gap)-(trial[i,1]-trial[i,-1]))
        assert residual<1e-13
        tested.append(dict(pair=i,gap=mp.nstr(gap,23),error=residual))
    audit.append(dict(clock=clock,count=len(data),optics=err1,detector=err2,precision=tested))
print(audit)
(folder/'crosscheck.json').write_text(json.dumps(audit,indent=2)+'\n',encoding='utf8')
