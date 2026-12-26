"""Predict, then seal. This program never imports the simulator or a grader."""
from pathlib import Path
import csv, sys
import numpy as np

def fields(path):
    with open(path+'.csv',newline='') as f:r=list(csv.DictReader(f))
    return {k:np.array([w[k] for w in r],dtype=str if k=='id' else float) for k in r[0]}
def fit(x,y,z,pen=.06):
    # Unpenalized constant. Penalty size is per training row.
    m=x.mean(0); s=np.maximum(.05,x.std(0))
    a=(x-m)/s
    return y.mean(0)+(z-m)/s@np.linalg.solve(a.T@a+len(x)*pen*np.eye(len(m)),a.T@(y-y.mean(0)))
def pre(d):
    ang=np.pi*d['phase']/6
    return np.column_stack((d['t'],np.log1p(d['age']),np.log1p(d['emptyAge']),d['opp'],
                            d['hits'],d['flips'],d['overlap'],d['sign'],d['aim']==1,
                            d['aim']==2,np.cos(ang),np.sin(ang),d['phase']%2,d['age']>=48))
def cross(x,y,group):
    out=np.zeros(len(y))
    for fold in range(6):
        test=group%6==fold
        out[test]=fit(x[~test],y[~test],x[test],.01)
    return out
def contrast(d,teacher=False):
    a=d['action'];sg=2*(2*a-1)
    assert np.all(d['propensity']==.5)
    # Fold allocation only. No identifier enters a predictor.
    groups=np.array([int(k.split('_')[2]) for k in d['id']])
    x=pre(d)
    if not teacher:
        # Deliberately local proxy. Value each heard letter in 480 ticks at one point.
        h=d['heard480']
        return sg*(h-cross(x,h,groups))-.03
    t=fields('learn_teacher')
    assert np.array_equal(t['id'],d['id'])
    y=t['net']/100
    yc=y+.03*a
    preadjust=sg*(yc-cross(x,yc,groups))-.03
    # Future opportunity count is fixed by the lower tape under both actions.
    richer=np.column_stack((x,d['activity']))
    adjusted=sg*(yc-cross(richer,yc,groups))-.03
    return sg*y,preadjust,adjusted,y+d['cost']/100

def category(d):
    # Four coarse groups. Three possible summaries of a single due window.
    g=(d['age']>=48)*2+(d['hits']>0).astype(int)
    return g,(d['due']+d['dueFlip']).astype(int)
def footprint(d,e):
    g,h=category(d);u,v=category(e)
    tab=np.full((4,2,3),.5)
    np.add.at(tab,(g,d['action'].astype(int),h),1)
    q=tab/tab.sum(2,keepdims=True)
    inc=np.maximum(q[:,1]-q[:,0],0)
    return inc.sum(1)[u],(inc/q[:,1])[u,v]
def predict(d,e):
    x,z=pre(d),pre(e)
    proxy=contrast(d,False)
    # Freeze the purely local rule before loading any teacher.
    local=fit(x,proxy,z)
    before,after=footprint(d,e)
    def obs(d,h):
        y=np.column_stack((pre(d),d['action']))
        return np.column_stack((y,d['heard120'],d['changes120'],d['available120'],
                                d['due'],d['dueFlip'])) if h else y
    def future(d):return d['heard480']-d['heard120']
    heard=[np.clip(fit(obs(d,h),future(d),obs(e,h)),0,180) for h in (0,120)]
    direct,preonly,net,points=contrast(d,True)
    # All teacher uses are from chosen training actions. Grade a deliberately simple
    # conversion from expected traffic to expected productive returns.
    rate=points.sum()/d['heardAll'].sum()
    pred={'id':e['id'],'local':local,'direct':fit(x,direct,z),'preonly':fit(x,preonly,z),
          'net':fit(x,net,z),'bound0':before,'bound40':after,
          'traffic0':heard[0],'traffic120':heard[1],
          'prod0':rate*heard[0],'prod120':rate*heard[1]}
    print('Training n, retries, retry charges, all bills, productive fraction',
          len(x),int(sum(d['action'])),.03*sum(d['action']),sum(d['cost'])/100,rate)
    for name,arr in [('direct',direct),('preonly',preonly),('net',net),('local',proxy)]:
        print('Pseudo',name,'mean variance sd',arr.mean(),arr.var(ddof=1),arr.std(ddof=1))
    return pred
if __name__=='__main__':
    d=fields('learn_local')
    for label in sys.argv[1:]:
        e=fields(label+'_local')
        result=predict(d,e)
        with open(label+'_sealed.csv','w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(result);w.writerows(zip(*result.values()))
