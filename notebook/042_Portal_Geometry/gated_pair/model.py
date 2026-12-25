"""Isolated vectorized historical 042 map. No calls to production code."""
from dataclasses import dataclass
from pathlib import Path
import csv, hashlib, json
import numpy as np
DIR=Path(__file__).resolve().parent
SOURCE=DIR.parent/'originals'/'portal_geometry.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='5e0048e843819f4972a71dbc8acfc4e491b3708698c0315ff671156f0b9598e3'
H=np.log((1+np.sqrt(5))/2)
K=np.array([1.,1.08,1.24])
R=(np.sqrt(5)-1)/2
INIT=np.array([.5+.1j,.3-.2j,.4+.3j])
LABELS=('norm','log20','h','v','memory','phase','signed','share0','share2','rel10','rel20')
MODES='HZI' # H historical, Z zero, I instantaneous
SIGNS=np.array([-1,0,1])
LAGS=(0,1,4,16,60,128,256)
def save(name,rows):
    with (DIR/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
def schedule(label='base',s=.84):
    with (DIR/'schedule.csv').open() as f:
        return {int(r['tick']):int(r['g']) for r in csv.DictReader(f) if r['window']==label and float(r['s'])==s}
def norm(x):return np.sqrt((np.abs(x)**2).sum(axis=-1))
def bounded(t):return t/(1+np.abs(t))
def J(x):return (x[...,0]*x[...,1].conj()*x[...,2]).imag
@dataclass
class State:
    x:np.ndarray
    h:np.ndarray
    v:np.ndarray
    m:np.ndarray
    c:np.ndarray
    mode:str
    def take(self,idx):
        return State(*(a[idx].copy() for a in (self.x,self.h,self.v,self.m,self.c)),self.mode)
    def copy(self):return self.take(slice(None))
    def triple(self):
        return State(*(np.repeat(a[:,None],3,axis=1) for a in (self.x,self.h,self.v,self.m,self.c)),self.mode)
    def fields(self):
        r=np.abs(self.x)
        n=norm(self.x)
        return np.stack([n,np.log(r[...,2]/r[...,0]),self.h,self.v,self.m,np.angle(self.x.sum(axis=-1)),J(self.x),
                         r[...,0]/n,r[...,2]/n,np.angle(self.x[...,1]*self.x[...,0].conj()),np.angle(self.x[...,2]*self.x[...,0].conj())],axis=-1)
def free(q,amp=0.,force=0.,local=True,k=K):
    # No A, gate, tape, wall clock or saved state in this update.
    x=q.x
    r=np.abs(x)
    u=np.exp(1j*np.angle(x))
    drift=.001*r*np.exp(1j*np.angle(u.sum(axis=-1)))[...,None]-.001*x
    nonlin=.05*x*(k*(1+np.asarray(amp)[...,None])-r*r)
    q.x=x+nonlin+.2*(x.sum(axis=-1,keepdims=True)-3*x)+drift
    q.c=(q.c+1)%12
    inst=R*bounded(norm(q.x))*np.cos(3*(np.pi/6*q.c-.244))
    if q.mode=='H':
        q.m=.99*q.m+.01*bounded(J(q.x))
        inst+=q.m
    elif q.mode=='I':
        inst+=bounded(J(q.x))
    else:assert q.mode=='Z'
    q.v=.8*q.v+.05*inst+((-.3*(q.h-H) if local else 0.)+force)
    q.h=q.h+q.v
def donor(a):
    return np.stack([bounded(norm(a.x)),np.exp(-2*(a.h-H)**2)],axis=-1)
def inputs(b,source,route='both'):
    rho,p=source[...,0],source[...,1]
    amp=.03*p*np.exp(-2*(b.h-H)**2)*(rho-.5)
    spring=-.1*(b.h-H)*p
    if route=='spring':amp=np.zeros_like(amp)
    if route=='gain':spring=np.zeros_like(spring)
    return np.stack([amp,spring],axis=-1)
def prepare(offset,c,side,mode):
    x=(INIT if side=='A' else INIT.conj())*np.exp(1j*offset[:,None])
    z=np.zeros(len(x))
    q=State(x,z,z,z,c.copy(),mode)
    for _ in range(500):free(q,local=False)
    q.h=np.full_like(z,.5*H)
    q.v=np.zeros_like(z)
    for _ in range(3000):free(q)
    return q
def turn(a,msg):
    q=a.triple()
    if msg=='phase':q.x*=np.exp(1j*.025*SIGNS[:,None])
    elif msg=='norm':q.x*=1+.01*SIGNS[:,None]
    else:raise ValueError(msg)
    return q
def send(a,msg,n,lead=0):
    y=turn(a,msg)
    tape=[]
    for tick in range(n+lead):
        if tick>=lead:tape.append(donor(y))
        free(y)
    return np.array(tape)
def write(b,tape,mask,route='both',record=False):
    y=b.triple()
    actual=[]
    assert len(tape)==len(mask)
    for source,g in zip(tape,mask):
        if g:
            f=inputs(y,source,route)
            free(y,f[...,0],f[...,1])
        else:
            f=np.zeros(y.h.shape+(2,))
            free(y)
        if record:actual.append(f)
    return y,np.array(actual)
def replay(b,received):
    y=b.triple()
    for f in received:free(y,f[...,0],f[...,1])
    return y
def evolve(y,lags=LAGS,k=K):
    y=y.copy()
    out=[]
    for tick in range(max(lags)+1):
        if tick in lags:out.append(y.fields())
        if tick<max(lags):free(y,k=k)
    r=np.array(out)
    assert np.isfinite(r).all()
    return r
def transplant(b,name):
    # At cut, all unselected variables come from the sign-zero twin.
    y=b.copy()
    twin=lambda a:np.repeat(a[:,1:2],3,axis=1)
    if name in ('whole','swap','free_swap'):pass
    else:
        for key in ('h','v','m'):
            if key not in {'shell':('h','v'),'h':('h',),'v':('v',),'memory':('m',)}.get(name,()):
                setattr(y,key,twin(getattr(b,key)))
        x=b.x
        z=twin(x)
        if name in ('reset','shell','h','v','memory'):y.x=z
        elif name=='oscillators':pass
        elif name=='norm':y.x=z*(norm(x)/norm(z))[...,None]
        elif name in ('shape','shape_swap','shape_covariant'):
            y.x=np.abs(x)*(norm(z)/norm(x))[...,None]*(z/np.abs(z))
        elif name=='phases':y.x=np.abs(z)*(x/np.abs(x))
        elif name=='relative_phases':
            y.x=np.abs(z)*(x/np.abs(x))*np.exp(1j*np.angle(z[...,0]*x[...,0].conj()))[...,None]
        elif name=='normalized':y.x=x*(norm(z)/norm(x))[...,None]
        elif name=='no_phases':
            y.h,y.v,y.m=b.h,b.v,b.m
            y.x=np.abs(x)*(z/np.abs(z))
        elif name=='no_norm':
            y.h,y.v,y.m=b.h,b.v,b.m
            y.x=x*(norm(z)/norm(x))[...,None]
        else:raise ValueError(name)
    if name in ('swap','shape_swap','shape_covariant','free_swap'):y.x=y.x[...,::-1].copy()
    return y

def load(side,mode):
    with np.load(DIR/'prepared.npz') as p:return State(*(p[side+mode+k] for k in ('x','h','v','m','c')),mode)
def layout(b,theta=0.):
    y=b.copy()
    y.x*=np.exp(1j*np.array([theta,0.,-theta]))
    return y
