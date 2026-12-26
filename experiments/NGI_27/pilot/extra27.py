"""Further controls. Rounding only at display."""
from fit27 import fields
import numpy as np
from score27 import pools
import csv
d=fields('learn_local')
teacher=fields('learn_teacher')
assert np.array_equal(d['id'],teacher['id'])
for k in (0,1):
    arm=d['action']==k
    print('training',k,arm.sum(),sum(d['cost'][arm])/100,sum(teacher['net'][arm])/100)
print('eligibility classes',np.unique((d['age']>=48).astype(int)*2+(d['hits']>0),return_counts=True))
for k,(base,n) in pools.items():
    d=fields(k+'_local');p=fields(k+'_sealed')
    with open(k+'_grade.csv') as f:r=list(csv.DictReader(f))
    assert list(d['id'])==list(p['id'])==[i['id'] for i in r]
    a=d['action']==1
    j=np.array([int(i['seed'])-base for i in r])
    v=p['net']>0
    t=np.array([int(i['delta']) for i in r])
    print(k,'n, scheduled settings, changed, paid only, fee-adjusted mean, net changes',
          len(t),24*n*(4 if k in ['calendar','grouped'] else 1),
          sum(t!=-3),sum(t==-3),round((t.mean()+3)/100,5),sum(t[v])/100)
    print('per-pair omitted totals',np.round((sum(t[v])-np.bincount(j,t*v,minlength=n)[[np.argmax(np.bincount(j,t*v,minlength=n)),np.argmin(np.bincount(j,t*v,minlength=n))]])/100,3))
    # Paired squared-error differences on exactly the same cases. Positive means better late.
    y=np.array([int(i['flip']) for i in r])
    late=np.array([int(i['late']) for i in r])
    weights=np.random.default_rng(911).multinomial(n,[1/n]*n,10000)
    for kind,b,target,off in [('bound',a,y,'40'),('traffic',a|~a,d['heard480']-d['heard120'],'120'),('prod',a|~a,late,'120')]:
        r0=p[kind+'0']; r1=p[kind+off]
        v0=np.bincount(j,b,minlength=n)
        v1=np.bincount(j,b*((target-r0)**2-(target-r1)**2),minlength=n)
        print(kind,round(v1.sum()/v0.sum(),7),np.round(np.quantile((weights@v1)/(weights@v0),[.025,.975]),7))
