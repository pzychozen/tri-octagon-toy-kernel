"""NGI 26. The decision uses past local readings only. Fit unpriced offline."""
import csv
from io import StringIO
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
from collections import defaultdict
import numpy as np

def load(name):
    with (here/(name+'.csv')).open(newline='') as f:
        return [{k:int(v) if k!='calendar' else int(v=='paired') for k,v in r.items()} for r in csv.DictReader(f)]

def save(name,rows):
    path=here/(name+'.csv')
    with StringIO(newline='') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
        if '--write' in sys.argv:
            path.write_bytes(f.getvalue().encode())
        else:
            assert path.read_text()==f.getvalue(),name

def col(a,k):return np.array([r[k] for r in a],float)
def delta(a,k):return col(a,'y'+k)-col(a,'x'+k)
def observed(a,k):return np.where(col(a,'selected')==1,col(a,'y'+k),col(a,'x'+k))
def features(a):
    def one(r):
        h,n=r['hits'],r['n']
        return [h>0,h/n,r['runs']/max(h,1),r['still']/max(h,1),r['s']/4800,n/(r['s']+1),
             min(240,r['age'])/240, r['word']==0,r['word']==7,r['prePaid']/24,
             *[r['phase']==i for i in range(12)],*[r['aim']==i for i in range(3)],r['p']]
    return np.array([one(r) for r in a],float)

def fit(x,y,penalty=.05):
    m=x.mean(axis=0)
    s=np.maximum(x.std(axis=0),.03)
    x=(x-m)/s
    weights=np.linalg.solve(x.T@x+penalty*len(x)*np.eye(x.shape[1]),x.T@(y-y.mean()))
    return lambda z:y.mean()+((z-m)/s)@weights

def liftfit(x,a,y):
    f=[fit(x[a==v],y[a==v]) for v in (0,1)]
    return lambda z:f[1](z)-f[0](z)

train,tune=load('train'),load('tune')
# Only the timing classifier sees schedule labels in the calibration set.
# There are no true productive rewards in any fitted target.
timing=fit(features(train),col(train,'calendar'))
def X(a):
    x=features(a)
    reg=(timing(x)>.5).astype(float)[:,None]
    return np.hstack([x,reg,reg*x[:,:10]])
def local(a,w):
    return observed(a,'due' if w==40 else 'c'+str(w))
assigned=col(tune,'selected')
rules={str(w):liftfit(X(tune),assigned,local(tune,w)) for w in (40,120,480)}
plain=liftfit(features(tune),assigned,local(tune,480))

def shuffle(deltaNet,charges,send):
    # Uniform permutation within each realized fee difference. Every shuffle
    # has exactly the same number of tries and the same whole-episode cost.
    total=0
    for k in np.unique(charges):
        mask=charges==k
        total+=send[mask].sum()*deltaNet[mask].mean()
    return total

def compare(a,tag):
    x=features(a);rx=X(a)
    d=delta(a,'all');cost=delta(a,'fees');net=d-cost/100
    sched=col(a,'calendar').astype(bool)
    pred=timing(x)>.5
    empty=col(a,'word')==0
    ruleset={'hold':np.zeros(len(a),bool),'send':np.ones(len(a),bool),'suspend':~empty,
          'estimatePaired':pred,'plain480':plain(x)>.03,
          **{'local'+k:f(rx)>.03 for k,f in rules.items()}}
    print(tag,'schedule',len(a),int((pred==sched).sum()),int(sched.sum()),int((pred&sched).sum()),int((~sched&~pred).sum()))
    for group,subset in [('all',np.ones(len(a),bool)),('paired',sched),('free',~sched),('reply',col(a,'reply')==1),('ordinary',col(a,'reply')==0),('empty',empty)]:
        for key,v in ruleset.items():
            send=v&subset
            z=send*net
            pair=np.bincount(col(a,'seed').astype(int)-235100,weights=z,minlength=128)
            result={'world':tag,'group':group,'policy':key,'n':int(subset.sum()),'tried':int(send.sum()),
                    'effectDelta':int((send*d).sum()),'costDelta':round((send*cost).sum()/100,2),
                    'gain':round(z.sum(),2),'sameCost':round(shuffle(net[subset],cost[subset],send[subset]),2),
                    'sameCount':round(send.sum()*net[subset].mean(),2),'winPairs':int((pair>1e-8).sum()),
                    'losePairs':int((pair< -1e-8).sum()),'dropBest':round(z.sum()-pair.max(),2),'dropWorst':round(z.sum()-pair.min(),2)}
            scores.append(result)
            if group=='all':print(key,*list(result.values())[4:])
        for w in (40,120,480):
            count=delta(a,'c'+str(w));same=delta(a,'a'+str(w));flips=delta(a,'f'+str(w))
            effect=delta(a,'r'+str(w));letters=col(a,'letters'+str(w))
            stats={'world':tag,'group':group,'n':int(subset.sum()),'h':w,
                  'changedLetters':int((subset&(letters>0)).sum()),
                  'changedCount':int((subset&(count!=0)).sum()),
                  'changedAimMatches':int((subset&(same!=0)).sum()),
                  'changedLocalFlips':int((subset&(flips!=0)).sum()),
                  'positive':int((subset&(effect>0)).sum()),'negative':int((subset&(effect<0)).sum()),
                  'effects':int(effect[subset].sum()),'lateOpposite':int((subset&(d*effect<0)).sum()),
                  'lateOnly':int((subset&(effect==0)&(d!=0)).sum()),'end':int(d[subset].sum())}
            horizons.append(stats)
            if group=='all':print('window',stats)
scores=[];horizons=[]
for dataset in ['test','other']:compare(load(dataset),dataset)
save('scores',scores);save('horizons',horizons)
