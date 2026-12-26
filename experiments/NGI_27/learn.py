"""NGI 27. One on-policy history at a time. Only the evaluator sees both potential scores."""
import csv
from collections import defaultdict
import numpy as np
from witness import ledger,verify,ROOT

def read(name):
    with (ROOT/(name+'.csv')).open(encoding='utf8') as f: return list(csv.DictReader(f))

N,T=512,424
def tape(seed,lo=24,hi=81):
    rng=np.random.default_rng(seed)
    # Every stream has its own latent blocks. A new block draws a fresh fair
    # population, which may be the same. No index or change reaches the policy.
    q=np.zeros((N,T),bool)
    for row in q:
        start=0
        while start<T:
            end=start+rng.integers(lo,hi)
            row[start:end]=rng.integers(2)
            start=end
    shared=rng.random(q.shape)<.25
    sched=np.where(shared,0,1+q.astype(int))
    return q,sched,rng.random(q.shape),rng.random(q.shape)<.5,rng.integers(512,size=q.shape)

def payoffs():
    events=ledger()
    score=np.array([[100*events[k,a][0][4]-events[k,a][0][5] for a in (0,1)] for k in (369,498,499)])
    flags=np.array([[events[k,a][1][498][4] for a in (0,1)] for k in (369,498,499)])
    assert flags.tolist()==[[0,0],[0,0],[1,0]]
    # This holds for these six rows, not for an arbitrary remote hit.
    assert all(e[498][4]==e[498][5] for r,e in events.values())
    omit=[r for r in read('probe') if r['probe']=='omit479' and r['retry']=='0']
    cost=np.array([int(x['points'])*100-int(x['fee100']) for x in omit])-score[:,0]
    sensor=np.array([int(x['heard']=='0') for x in omit])
    assert cost.tolist()==[1,1,-299] and np.array_equal(sensor,flags[:,0])
    return score,flags,cost,sensor

SCORE,FLAG,OMIT,PIN=payoffs()
raw=defaultdict(list)
for x in read('responses'): raw[x['kind']].append([int(x['zero']),int(x['one'])])
bank={key:np.array(rows) for key,rows in raw.items()}
assert all(b.shape==(512,2) for b in bank.values())
availability=defaultdict(lambda:np.zeros(T,bool))
for r in read('return_slots'):
    availability[(r['run'],r['mode'])][int(r['period'])]=int(r['arrivals'])>0

def observe(kind,world,available,rate):
    # Schedule messages BEFORE the action, on random examination rounds only.
    # Hold is compulsory on an examination. Same sampled slots in all arms.
    _,s,draw,_,idx=world
    probe=(draw<rate)&available
    raw=FLAG[s,0]
    if kind in bank:
        signal=bank[kind][idx,raw]
    elif kind=='shuffled':
        # Exchange messages only among contemporaneous scheduled transmissions.
        # Counts, slot and activity preserved exactly in every column.
        rng=np.random.default_rng(45035)
        signal=raw.copy()
        for t in range(T):
            active=probe[:,t]
            signal[active,t]=rng.permutation(raw[active,t])
    elif kind=='credit':signal=raw
    elif kind=='pin':signal=PIN[s]
    elif kind=='score':signal=(SCORE[s,0]>16266).astype(int) # only realized hold score
    elif kind=='first':signal=np.zeros_like(s) # a withheld B cannot flip at 366
    elif kind=='local':signal=np.zeros_like(s) # heard C in all three at 517
    else: raise ValueError(kind)
    return probe,np.where(probe,signal,-1)

def memory(probe,signal):
    # An episode finishes before the next decision. At row t, use ONLY
    # nonerased observations through row t-1. No signal seen yet counts as 0.
    state=np.zeros_like(signal)
    for t in range(1,T):
        prev=state[:,t-1]
        x=signal[:,t-1]
        state[:,t]=np.where(x<0,prev,(prev%2)*2+x)
    return state

def train(data):
    _,s,_,assigned,_=data
    probe,obs=observe('clean',data,True,.125)
    feature=memory(probe,obs)
    actual=assigned & ~probe
    realized=SCORE[s,actual.astype(int)]
    rule=np.zeros(4,bool)
    rows=[]
    for j in range(4):
        choose=(feature==j)&~probe
        h=realized[choose & ~actual]
        r=realized[choose & actual]
        diff=(r.mean()-h.mean())/100
        rule[j]=diff>0
        rows.append(dict(last_two=f'{j:02b}',holds=h.size,retries=r.size,estimated_gain=round(diff,6),retry=int(rule[j])))
    verify('training',rows)
    return rule

rule=train(tape(270347))
def run(data,kind,rate=.125,available=True,fee=2,policy='fit',details=False):
    q,s,draw,coin,_=data
    probe,x=observe(kind,data,available,rate)
    state=memory(probe,x)
    want=rule[state]
    if policy=='fair':want=coin
    if policy=='hold':want=np.zeros_like(q)
    if policy=='retry':want=np.ones_like(q)
    if policy=='oracle':want=~q # illustrative full-information ceiling only
    retry=want&~probe
    report=probe if kind in bank or kind=='shuffled' else np.zeros_like(q)
    cost=report*fee
    delta=SCORE[s,1]-SCORE[s,0]
    adjustment=OMIT[s]*probe if kind=='pin' else np.zeros_like(delta)
    gain=delta*retry-cost+adjustment
    paired=(gain-delta).sum(1)/100/T
    # Opportunity cost for being forced to hold when the policy preferred retry.
    exploration=delta[probe & want].sum()/100
    # Count how often the intended action tracks a new preferred action.
    # Stop at the next real switch. Never score initial block as a switch.
    if details:
        starts=np.argwhere(q[:,1:]!=q[:,:-1])
        latency=[]
        for i,j in starts:
            t=j+1
            while t<T and q[i,t]==q[i,j+1] and want[i,t]==q[i,t]: t+=1
            latency.append(-1 if t==T or q[i,t]!=q[i,j+1] else t-j-1)
        ok=[n for n in latency if n>=0]
        detail=dict(changes=len(latency),responded=len(ok),median_if_responded=float(np.median(ok)) if ok else '',
                    within8=sum(0<=n<=8 for n in latency),
                    forced_cost=round(exploration,3),omission_cost=round(-adjustment.sum()/100,3))
    else: detail={}
    result=dict(channel=kind,policy=policy,rate=rate,offers=q.size,forced=int(probe.sum()),retry=int(retry.sum()),
        receipts=int((x>=0).sum()),wire_points=round(cost.sum()/100,3),gain_per1000=round(gain.mean()*10,4),
        vs_retry_per1000=round(paired.mean()*1000,4),se_per1000=round(paired.std(ddof=1)*1000/np.sqrt(N),4),
        intended_correct=round((want!=q).mean(),6),**detail)
    return result,paired, (want,x,probe,gain)
if __name__=='__main__':
    for cohort,seed in [('test',275193),('repeat',285193)]:
        world=tape(seed)
        results=[];traces=[];per_stream={}
        for kind,rate,policy in [('local',0,'hold'),('local',0,'retry'),('local',0,'fair'),('local',0,'oracle')]+[
                (k,.125,'fit') for k in ['local','first','credit','score','pin','clean','noise','loud','shuffled','passive','blocked','offset','forged']]:
            row,p,(want,x,probe,gain)=run(world,kind,rate,policy=policy,details=True)
            results.append(row)
            per_stream[kind if rate else policy]=p
            if cohort=='test' and rate and kind in ('clean','pin','shuffled'):
                for t in range(T):
                    traces.append(dict(channel=kind,episode=t+1,truth='Q' if world[0][0,t] else 'P',
                        forced=int(probe[0,t]),intent=int(want[0,t]),receipt=x[0,t],net100=gain[0,t]))
        assert np.allclose(per_stream['clean'],per_stream['credit']-.02*(world[2]<.125).mean(1))
        assert np.array_equal(per_stream['first'],per_stream['local'])
        verify(cohort,results)
        if traces:verify('example',traces)
        verify(cohort+'_paired',[{'stream':i,**{k:round(v[i],8) for k,v in per_stream.items()}} for i in range(N)])
    rows=[]
    for family,lo,hi in [('regular',24,81),('short',3,11),('iid',1,2),('long',160,241)]:
        population=tape(293517,lo,hi)
        for rate in [0,.03125,.0625,.125,.25,.5]:
            for kind in ('clean','pin','shuffled'):
                rows.append(dict(family=family,**run(population,kind,rate)[0]))
    verify('frequency',rows)
    world=tape(295127)
    rows=[]
    for (runid,mode),mask in availability.items():
        rng=np.random.default_rng(27)
        # Bridge control: let pre-existing return activity qualify the current
        # round and the next 11. No future slot can authorize an earlier probe.
        traces=np.convolve(mask.astype(int),np.ones(12,dtype=int))[:T]>0
        for timing,use in [('original',mask),('shuffled',rng.permutation(mask)),('linger12',traces)]:
            rows.append(dict(preparation=runid,mode=mode,timing=timing,open_windows=int(use.sum()),
                **run(world,'clean',available=use)[0]))
    verify('return_policy',rows)
    print('Model',rule,'verified 2 test cohorts, switching rates and 13 return calendars.')
