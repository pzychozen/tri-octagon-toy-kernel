"""Evaluation only. Pair resampling holds all settings and schedules together."""
from fit27 import fields
import sys
import numpy as np
import csv

pools={'calendar':(275100,96),'grouped':(275196,32),'fresh':(427100,256),'repeat':(447100,256)}
def score(name):
    e=fields(name+'_local')
    p=fields(name+'_sealed')
    with open(name+'_grade.csv',newline='') as f: rows=list(csv.DictReader(f))
    assert list(e['id'])==list(p['id'])==[r['id'] for r in rows]
    g=lambda k:np.array([int(r[k]) for r in rows])
    lo,n=pools[name]
    ix=g('seed')-lo
    assert all((0<=ix)&(ix<n))
    fold=lambda v:np.bincount(ix,weights=v,minlength=n)
    delta=g('delta')/100
    N=len(delta);ones=np.ones(N)
    counts=fold(ones);total=fold(delta)
    rng=np.random.default_rng(27008)
    w=rng.multinomial(n,np.full(n,1/n),size=10000)
    def ratio(w):
        return 1000*w/(counts.sum())
    def boot(a):
        # Estimate deployment gain per 1,000 eligible offers.
        return np.quantile(1000*(w@a)/(w@counts),[.025,.975])
    def drop(a):
        return 1000*(a.sum()-a)/(N-counts)
    def interval(v):return np.round([v.min(),v.max()],3)
    def rmse(a):return round(float(np.mean(a*a)**.5),4)
    print('\n',name,'pairs, active, offers, flips, direct, effects > 0, < fee, = fee, total change, net vs hold')
    print(n,np.count_nonzero(counts),N,sum(g('flip')),sum(g('direct')),sum(g('delta')>0),
          sum(g('delta')< -3),sum(g('delta')==-3),sum(g('gain')),round(sum(delta),2))
    policies={'hold':ones*0,'always':ones,'quiet48':e['age']>=48,'quiet28':e['age']>=28,
              **{k:p[k]>0 for k in ('local','direct','preonly','net')}}
    for k,v in policies.items():
        a=fold(delta*v)
        f=v.mean()
        excess=a-f*total
        print(k,'count',int(sum(v)),'flips',int(v@g('flip')),'net,random,edge,per1k',
              np.round([a.sum(),f*total.sum(),excess.sum(),ratio(a.sum())],3),
              'CI',interval(boot(a)),'LOO',interval(drop(a)),
              'edge CI',interval(boot(excess)),'edge LOO',interval(drop(excess)))
    print('net prediction mean, RMSE, zero RMSE, mean fee-only RMSE',
          p['net'].mean(),rmse(p['net']-delta),rmse(delta),rmse(delta+.03))
    v=policies['net']
    pnl=delta*v;pn=fold(pnl)
    print('net policy, most negative and most positive pair, settings')
    for j in [pn.argmin(),pn.argmax()]:print(lo+j,round(pn[j],3),sum(v[ix==j]))
    for cat in ['paired','free']:
        j=np.array([r['cal']==cat for r in rows])
        print(cat,'n, retry, flips, chosen gain, always gain',sum(j),sum(v&j),sum(g('flip')[j]),
              round(pnl[j].sum(),3),round(delta[j].sum(),3))
    a=e['action']==1; y=g('flip')[a]
    print('Observed retry cohort n, flips, avg risks, Brier at zero, offer, +40',len(y),y.sum(),
          np.round([p[k][a].mean() for k in ('bound0','bound40')],6),
          np.round([y.mean()]+[((p[k][a]-y)**2).mean() for k in ('bound0','bound40')],6))
    for kind,target in [('traffic',e['heard480']-e['heard120']),('prod',g('late'))]:
        print(kind,'n mean, zero RMSE, offer RMSE, +120 RMSE',N,round(target.mean(),3),
              rmse(target),rmse(target-p[kind+'0']),rmse(target-p[kind+'120']))
    dd=fold(delta*(policies['net'].astype(int)-policies['local'].astype(int)))
    print('Net minus local per1k, CI, LOO',round(ratio(dd.sum()),3),interval(boot(dd)),interval(drop(dd)))
if __name__=='__main__':
    for name in sys.argv[1:]: score(name)
