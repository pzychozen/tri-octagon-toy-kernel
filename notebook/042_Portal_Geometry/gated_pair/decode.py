"""One current B sample at a known lag. Fit per B clock residue only."""
from model import *
N=768
CAL=256
IDX=np.arange(N)
TEST=IDX>=CAL
rng=np.random.default_rng(4244042)
D=len(LABELS)
IMPOSED=(0.,1e-12,1e-10,1e-9)
FLOOR=1.e-12
sig=np.array([-1,1])
with np.load(DIR/'prepared.npz') as f:order=f['order']
def train(X,c,scalar=None):
    # Shape pairs × 2 signs × fields, standard physical units.
    rules=[]
    for residue in range(4):
        a=X[(c%4==residue)&~TEST]
        means=a.mean(axis=0)
        d=means[1]-means[0]
        center=means.mean(axis=0)
        if scalar is None:
            z=(a-means).reshape(-1,D)
            # Ridge in units of the readouts. Use SVD to handle aliased fields.
            _,w,V=np.linalg.svd(z,full_matrices=False)
            u=V.T@((V@d)/(w*w/(len(z)-2)+FLOOR**2))
        else:
            u=np.zeros(D)
            u[scalar]=np.sign(d[scalar])
        u=u/max(np.linalg.norm(u),1e-100)
        if u@d<FLOOR:u*=0
        rules.append((center,u))
    return np.asarray(rules)
def scores(X,c,rules):
    rules=rules[c%4]
    return ((X-rules[:,None,0])*rules[:,None,1]).sum(axis=-1)
def evaluate(S,floor=FLOOR):
    t=S[TEST]*sig
    ties=np.abs(t)<=floor
    y=np.where(ties,.5,t>0)
    pair=y.mean(axis=1)
    p=pair.mean()
    err=np.sqrt(np.log(40)/(2*len(pair))) # independent paired blocks, 95% marginal
    return dict(accuracy=p,lo=max(0,p-err),hi=min(1,p+err),right=int((t>floor).sum()),unresolved=int(ties.sum()),
                exact_ties=int((t==0).sum()),wrong=int((t< -floor).sum()),
                randomized_first=y[np.arange(len(pair)),(order[TEST]+1)//2].mean())
def split(x):return x[:,[0,2],:]
def summaries(q,c,condition,msg,lags=LAGS,reference=None,keep=False):
    out=[];values=[];rules=[];margins=[]
    for lag,m in zip(lags,q):
        clock=(c+lag)%12
        X=split(m)
        twin=X-m[:,1:2]
        shared=dict(condition=condition,msg=msg,lag=lag)
        for i,key in enumerate(LABELS):
            v=X[TEST,1,i]-X[TEST,0,i]
            values.append(dict(**shared,field=key,median_abs=np.median(abs(v)),q05=np.quantile(abs(v),.05),q95=np.quantile(abs(v),.95),
                               max_abs=max(abs(v)),median_signed=np.median(v),pairs_above_1e12=int(sum(abs(v)>FLOOR)),pairs_above_1e9=int(sum(abs(v)>1e-9))))
        for method,src,k in [('B',X,None),('B_norm',X,0),('B_phase',X,5),('B_ratio',X,1),
                             ('twin',twin,None),('twin_norm',twin,0),('twin_phase',twin,5),('twin_ratio',twin,1)]:
            fit=train(src,clock,k)
            s=scores(src,clock,fit)
            if method=='B':
                rules.append(fit)
                margins.append(s)
            for noise in IMPOSED if method in ('B','twin','B_phase') else (0.,):
                # Independent one-shot sensor noise on each coordinate. Twin measured separately.
                sn=s
                if noise:
                    err=rng.normal(0,noise,src.shape)
                    if method=='twin':err-=rng.normal(0,noise,(N,1,D))
                    sn=scores(src+err,clock,fit)
                out.append(dict(**shared,readout=method,noise_sd=noise,**evaluate(sn)))
        if reference is not None:
            diff=X-reference[lags.index(lag)][:,None]
            for method,k in [('saved_free',None),('saved_phase',5)]:
                fit=train(diff,clock,k)
                out.append(dict(**shared,readout=method,noise_sd=0.,**evaluate(scores(diff,clock,fit))))
    return out,values,np.array(rules),np.array(margins)
