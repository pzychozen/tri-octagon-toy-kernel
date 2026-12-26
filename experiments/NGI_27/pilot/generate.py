"""Generate blinded records. Only the grader has both arms. No repository edits."""
from pathlib import Path
import sys, random, csv, zlib, base64
from multiprocessing import Pool
import clock27 as c
from itertools import product

def extend():
    if 427100 not in c.SEEDS:
        raw=zlib.decompress(base64.b64decode(Path('fresh.b64').read_text()))
        assert len(raw)==512*c.N
        c.SEEDS.extend(range(427100,427356))
        c.SEEDS.extend(range(447100,447356))
        c.DATA+=raw

def actor(L,R,result,b):
    heard=result[2]
    t,k=result[3]
    signs=1; last=paid=-100000; word=7; age0=None
    opp=hits=flips=0
    for i in range(b,t+1,2):
        j=L[i];d=heard[i]
        if d>=0:
            last=i
            word &= sum(1<<a for a in range(3) if i>=36+2*a and L[i-36-2*a]>=0)
            if not word and age0 is None:age0=i
            if d==j:signs=-signs
        if i>t-120:
            opp+=j>=0;hits+=d>=0;flips+=d>=0 and d==j
        if j>=0 and i-last>24 and i-paid>=48:
            if word:paid=i
            else:assert i==t
    assert L[t]>=0 and (L[t]-signs)%3==k and word==0
    # All prefix fields come from the lower clock, no fields from the environment.
    return dict(t=t,aim=k,sign=signs,age=t-last,emptyAge=t-age0,opp=opp,hits=hits,flips=flips,
                phase=t%12,overlap=int(R[t] in (3,5,6)))
def local(L,R,result,b):
    t,k=result[3]
    d=result[2]
    prefix=actor(L,R,result,b)
    z={}
    for h in [40,120,480]:
        rr=range(t+2,min(c.N,t+h+1),2)
        z['heard'+str(h)]=sum(d[i]>=0 for i in rr)
        z['changes'+str(h)]=sum(d[i]>=0 and d[i]==L[i] for i in rr)
        z['available'+str(h)]=sum(L[i]>=0 for i in rr)
    z['due']=int(any(d[i]>=0 for i in range(t+36,min(t+41,c.N),2)))
    z['dueFlip']=int(any(d[i]>=0 and d[i]==L[i] for i in range(t+36,min(t+41,c.N),2)))
    z['activity']=sum(L[i]>=0 for i in range(t+2,c.N,2))
    z['heardAll']=sum(v>=0 for v in d)
    return prefix,z

def later(chosen,env,mode):
    # Grader only. Count rewarded signals received during offsets 121 to 480.
    L,R,F,exits,allowed,D,b=env
    t=chosen[3][0]
    allpoints=tail=0
    for i in range(b,c.N-2*D,2):
        m=i+D
        if F[m]==mode or exits[m]<0:continue
        q0=chosen[0][m-2] if i>=2 else 1
        if q0!=chosen[0][m] and chosen[2][m+D]>=0:
            allpoints+=1
            tail+=t+120<m+D<=t+480
    assert allpoints==chosen[4]
    return tail

def work(arg):
    setname,s,rep,drawseed=arg
    if s>=427100:extend()
    salt=100003*rep
    L,R,U,F,free,allowed=c.world(s,salt)
    rng=random.Random(drawseed)
    output=[]
    for D,b,cal in product((18,19,20),(0,1),('paired','free')):
        exits=free
        if cal=='paired':
            exits=[-1]*c.N
            for m in range((D+b)%2,c.N,2):
                if c.coin(s+salt,D,b,m,0)>=.25:exits[m]=U[m]
        env=L,R,F,exits,allowed,D,b
        donor=c.run(*env,0)
        for mode in [0,1]:
            A=rng.getrandbits(1)
            picked=c.run(*env,mode,donor,bool(A))
            if picked[3] is None:continue
            t,k=picked[3]; m=t+D
            prefix,z=local(L,R,picked,b)
            prefix['id']=setname+'_'+str(rep)+'_'+str(s)+'_'+str(len(output))
            record=dict(**prefix,action=A,propensity=.5,**z,cost=picked[5])
            teacher=dict(id=prefix['id'],net=picked[4]*100-picked[5])
            if setname=='learn':
                output.append((record,teacher,None))
                continue
            unpicked=c.run(*env,mode,donor,not A)
            assert actor(L,R,unpicked,b)=={k:v for k,v in prefix.items() if k!='id'}
            hold,retry=(picked,unpicked) if A==0 else (unpicked,picked)
            assert hold[3]==retry[3] and hold[2][:t+2*D]==retry[2][:t+2*D]
            flip=int(m<c.N and F[m]!=mode and exits[m]==k)
            first=int(flip and t+2*D<c.N and retry[2][t+2*D]>=0)
            gain=retry[4]-hold[4];bill=retry[5]-hold[5]
            if not flip:assert (gain,bill)==(0,3) and hold[:3]==retry[:3]
            grade=dict(id=prefix['id'],seed=s,rep=rep,D=D,b=b,cal=cal,mode=mode,
                       flip=flip,direct=first,gain=gain,bill=bill,delta=100*gain-bill,
                       hold=hold[4],retry=retry[4],late=later(picked,env,mode))
            output.append((record,teacher,grade))
    return output

def collect(name,seeds,reps,seed):
    randomizer=random.Random(seed)
    inputs=[(name,s,i,randomizer.getrandbits(64)) for s in seeds for i in reps]
    with Pool(5) as pool: batches=pool.map(work,inputs,chunksize=4)
    # Avoid reordering observations by outcome.
    rr=[r for batch in batches for r in batch]
    for n,label in enumerate(['local','teacher','grade']):
        if name=='learn' and label=='grade':continue
        with open(name+'_'+label+'.csv','w',newline='') as f:
            w=csv.DictWriter(f,list(rr[0][n]),lineterminator='\n')
            w.writeheader();w.writerows(row[n] for row in rr)
    print(name,len(rr),flush=True)

if __name__=='__main__':
    if 'develop' in sys.argv:
        collect('learn',range(275100,275196),range(1,25),40001)
        collect('calendar',range(275100,275196),range(51,55),40002)
        collect('grouped',range(275196,275228),range(51,55),40003)
    if 'final' in sys.argv:
        collect('fresh',range(427100,427356),[0],40004)
        collect('repeat',range(447100,447356),[0],40005)
