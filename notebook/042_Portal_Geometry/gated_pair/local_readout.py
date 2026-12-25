"""Second, local decoder with new held-out preparations. Calibration uses only the original 256 pairs."""
from decode import *
from itertools import combinations
base=np.load('trials.npz')
newrng=np.random.default_rng(91342044)
a=newrng.uniform(-.06,.06,N);b=newrng.uniform(-.06,.06,N)
clock=np.arange(N)
B=prepare(b,clock//4%4,'B','Z')
np.savez_compressed('fresh.npz',a=a,b=b,ca=clock%4,cb=clock//4%4)
def distance(ref,points):
    # Distance to segments joining the nearest four calibration points of a given sign.
    error=ref[None]-points[:,None]
    ind=np.argpartition((error**2).sum(axis=2),3,axis=1)[:,:4]
    t=np.arange(len(points))[:,None]
    e=error[t,ind]
    best=np.full(len(points),np.inf)
    for i,j in combinations(range(4),2):
        delta=e[:,j]-e[:,i]
        r=np.clip(-(e[:,i]*delta).sum(axis=1)/np.maximum((delta**2).sum(axis=1),1.e-60),0,1)
        best=np.minimum(best,np.linalg.norm(e[:,i]+r[:,None]*delta,axis=1))
    return best
def margins(cal,pts,c):
    out=np.zeros(pts.shape[:2])
    for k in range(4):
        train=cal[(c%4==k)&~TEST]
        test=(c%4==k)&TEST
        q=pts[test].reshape(-1,pts.shape[-1])
        minus=distance(train[:,0],q)
        plus=distance(train[:,1],q)
        out[test]=((minus-plus)/2).reshape(-1,2)
    return out
def measure(name,src,actual,msg,lag,c,noise=0.,subset=(0,1,2,3),trial='standard'):
    ref=split(src)[:,:,subset]
    pts=split(actual)[:,:,subset]
    if noise:pts=pts+newrng.normal(0,noise,pts.shape)
    m=margins(ref,pts,c)
    rows.append(dict(condition=name,msg=msg,lag=lag,readout=trial,noise_sd=noise,**evaluate(m)))
    return m
rows=[]
all_margins={}
for ma,msg in [('H','phase'),('I','phase'),('Z','phase'),('Z','norm')]:
    key=ma+'Z'
    A=prepare(a,clock%4,'A',ma)
    src=send(A,msg,7)
    z=write(B,src,[1]*7)[0]
    X=evolve(z)
    reference=base[key+'_'+msg]
    alt=src.copy()
    for i in range(16):
        cell=IDX[(clock%16==i)&TEST]
        flip=newrng.permutation(cell)[:len(cell)//2]
        alt[:,flip]=alt[:,flip,::-1]
    control=evolve(write(B,alt,[1]*7)[0])
    for j,lag in enumerate(LAGS):
        c=z.c[:,0]+lag
        for noise in (0.,1.e-12,1.e-10,1.e-9,1.e-8,1.e-7):
            out=measure(key,reference[j],X[j],msg,lag,c,noise)
            all_margins[f'{key}_{msg}_{lag}_{noise}']=out[TEST]
        measure(key,reference[j],control[j],msg,lag,c,trial='shuffle')
        measure(key,reference[j],X[j],msg,lag,c,subset=(0,1),trial='oscillators')
        measure(key,reference[j],X[j],msg,lag,c,subset=(2,3),trial='shell')
        measure(key,reference[j],X[j],msg,lag,c,subset=(2,),trial='position')
        measure(key,reference[j],X[j],msg,lag,c,subset=(3,),trial='velocity')
        measure(key,reference[j],X[j],msg,lag,c,subset=(0,2,3),trial='without_ratio')
        measure(key,reference[j],X[j],msg,lag,c,subset=(1,),trial='ratio')
    if key=='HZ':
        # Same noise for all three sign twins at preparation. No adjustment to fitted readout.
        jitter=np.random.default_rng(30241).standard_normal((2,N))
        for sigma in (1.e-9,1.e-8,1.e-7,1.e-6):
            noisy=B.copy()
            noisy.h+=sigma*jitter[0];noisy.v+=sigma*jitter[1]
            perturbed=evolve(write(noisy,src,[1]*7)[0])
            for j,lag in enumerate(LAGS):
                measure(key,reference[j],perturbed[j],msg,lag,z.c[:,0]+lag,trial='init_'+str(sigma))
    print(key,msg,[round(r['accuracy'],4) for r in rows if r['msg']==msg and r['condition']==key and r['readout']=='standard' and r['noise_sd']==0],flush=True)
save('local_scores',rows)
np.savez_compressed('local_margins.npz',**all_margins)
