"""NGI 28. Learn the information yield of an inner-clock intervention.
Fixed outer observer. No labels, rewards from a grader, or unchosen readings in training.
Run python -B attention.py to verify, --write to generate.
"""
from pathlib import Path
import csv,io,sys
import numpy as np

ROOT=Path(__file__).resolve().parent
LABELS=['steady','half','third','quarter','rotate','resize']
COST=np.array([0.,.10,.10,.10,.10,.10])
CASES=['one','two','three','four','twelve','projection','radius','weak']
EDGES=np.array([.25,.5,.75,1,1.25,1.5,2,2.5,3,4,5,6,8])
def save(name,rows):
    path=ROOT/(name+'.csv')
    s=io.StringIO()
    w=csv.DictWriter(s,fieldnames=rows[0],lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    if '--write' in sys.argv:path.write_text(s.getvalue(),encoding='utf8',newline='\n')
    else: assert path.read_text(encoding='utf8')==s.getvalue(), name

def experiments(n,seed,holdout=False):
    rng=np.random.default_rng(seed)
    case=rng.integers(len(CASES),size=n)
    # Draw all target coordinates before the corresponding measurement.
    j=rng.integers(32,256,size=n)
    w=rng.choice([3,7,11,13,17] if holdout else [2,4,8,12,16],size=n)
    sigma=rng.choice([-1.,1.],size=n)
    m=np.array([1,2,3,4,12,0,0,1])[case]
    u=rng.uniform(.12,.44,n)
    noise=rng.normal(size=n)
    truth=rng.integers(2,size=n)
    a=np.zeros((n,7,2))
    for col,part in enumerate([0,.5,1/3,.25,0,0,.2]):
        # z is the height on the 047 half torus, or a fixed z ring
        # for the radial null. All regular y measurements are identical
        # under the two hypotheses. Suppress floating point pseudo-cues.
        q=(j+part)/256
        decay=np.exp(-.1*(.125+q))
        scale=.84 if col==5 else 1
        z=scale*(2**-.5+.5)/3*np.cos(np.pi*q)
        rho=scale*(2/np.sqrt(6)+(2**-.5+.5)/3*np.sin(np.pi*q))
        for h in (0,1):
            turns=((w*j)%256 + w*part)/256 + (m*part*h)%1
            angle=np.pi/2+2*np.pi*turns
            x,y=rho*np.cos(angle),rho*np.sin(angle)
            vx=decay*(sigma*np.sin(z)+1.2*np.cos(y))
            vy=decay*(.8*sigma*np.sin(x)+np.cos(z))
            # A 120 degree rotation of the readout axis from y toward x.
            value=vy if col!=4 else -.5*vy+np.sqrt(.75)*vx
            # +/- unforced x shear, independent of x. y readout vanishes.
            value=np.where(case==5,(2*h-1)*decay*np.sin(z)*(np.sqrt(.75) if col==4 else 0),value)
            # A separate latitude at z=pi/4. Velocity y = +/- sin(8z) exp(-6.4 t).
            # Use shorter time t=(.125+q)/64 here, with a known fixed scale.
            value=np.where(case==6,(2*h-1)*decay*(np.sin(2*np.pi*scale) if col==5 else 0),value)
            # Weak channel: uniform instrument attenuation, fixed detector noise.
            a[:,col,h]=np.where(case==7,.025*value,value)
    assert np.max(abs(a[:,0,0]-a[:,0,1]))<1e-12
    assert np.max(abs(a[case==4,:6,0]-a[case==4,:6,1]))<1e-12
    delta=abs(a[:,:,1]-a[:,:,0])/u[:,None]
    return dict(fifth=delta[:,6],a=a,delta=delta[:,:6],bins=np.searchsorted(EDGES,delta[:,:6]),j=j,w=w,u=u,guess=u,case=case,
                truth=truth,noise=noise,rng=rng)

def read(e,choice,scale=1.,wrong=False):
    # The observer sees one scalar from its chosen action. Grading is separate.
    i=np.arange(len(choice))
    pred=e['a'][i,choice]
    actual=pred[i,e['truth'] ^ int(wrong)] + scale*e['noise']*e['u']
    ll=(actual-pred.mean(1))*(pred[:,1]-pred[:,0])/e['guess']**2
    p=1/(1+np.exp(-ll.clip(-700,700)))
    # Equal prior. Expected entropy reduction is information only under calibration.
    def h(x):return -x*np.log2(np.maximum(x,1e-300))
    return 1-h(p)-h(1-p),ll

def fit():
    e=experiments(131072,280347)
    choice=e['rng'].integers(1,len(LABELS),size=len(e['j']))
    seen=e['bins'][np.arange(len(choice)),choice]
    info,_=read(e,choice)
    count=np.bincount(seen,minlength=len(EDGES)+1)
    est=np.bincount(seen,weights=info,minlength=len(count))/np.maximum(1,count)
    assert count.min()>100
    save('bins',[dict(lower=lo,observations=n,mean_bits=round(g,7)) for lo,n,g in zip([0,*EDGES],count,est)])
    return est

def summary(e,actions,arm,cohort,scale=1.,wrong=False,price=COST):
    info,ll=read(e,actions,scale,wrong)
    true=e['truth']
    grade=1-np.logaddexp(0,(1-2*true)*ll)/np.log(2)
    success=np.where(ll==0,.5,(ll>0)==true)
    rows=[]
    for j,cat in enumerate(['all']+CASES):
        use=np.ones(len(actions),bool) if j==0 else e['case']==j-1
        avg=lambda z:round(z[use].mean(),7)
        net=grade-price[actions]
        rows.append(dict(cohort=cohort,policy=arm,family=cat,n=use.sum(),
            **dict(zip(LABELS+['fifth'],np.bincount(actions[use],minlength=7))),
            moved=avg(actions>0),internal_bits=avg(info),true_bits=avg(grade),
            net_bits=avg(net),accuracy=avg(success)))
    return rows,net

def decision(delta,table):
    # No state identifier, realized sample, noise draw or truth here.
    cost=np.full(delta.shape[1],.10)
    cost[0]=0.
    gain=table[np.searchsorted(EDGES,delta)]-cost
    gain[:,0]=0.
    return np.argmax(gain,axis=1)

def policies(e,table):
    n=len(e['j'])
    pick=decision(e['delta'],table)
    rand=e['rng'].permutation(pick)
    assert np.array_equal(np.bincount(pick),np.bincount(rand))
    best=np.argmax(e['delta'],axis=1)
    # Independent model-based control, no learned table.
    # E[1+log2 p(correct)] for Gaussian mean separation d in sigma units.
    points,weights=np.polynomial.hermite.hermgauss(80)
    grid=np.linspace(0,12,12001)
    mi=1-np.logaddexp(0,-grid[:,None]**2/2-np.sqrt(2)*grid[:,None]*points)@weights/(np.log(2)*np.sqrt(np.pi))
    analytic=np.where(np.interp(e['delta'].max(1),grid,mi)>.10,best,0)
    return [('learned',pick),('shuffled',rand),('max_separation',best),('analytic',analytic),
            ('random',e['rng'].integers(1,6,size=n))]+[
            (name,np.full(n,i)) for i,name in enumerate(LABELS)]

if __name__=='__main__':
    table=fit()
    rows=[];paired=[];traces=[]
    for tag,s in [('fresh',281047),('repeat',282047)]:
        e=experiments(65536,s,True)
        for i,(name,act) in enumerate(policies(e,table)):
            lines,net=summary(e,act,name,tag)
            rows.extend(lines)
            if not i:
                base=net
                for j in range(256):
                    traces.append(dict(cohort=tag,case=CASES[e['case'][j]],j=e['j'][j],turns=e['w'][j],
                        **{k:round(e['delta'][j,c],5) for c,k in enumerate(LABELS)},choice=LABELS[act[j]]))
                for fault,sig,inv in [('louder',3,False),('swapped',1,True)]:
                    rows.extend(summary(e,act,name,tag+'_'+fault,sig,inv)[0])
            diff=base-net
            paired.append(dict(cohort=tag,other=name,mean=round(diff.mean(),8),se=round(diff.std(ddof=1)/len(diff)**.5,8)))
            print(tag,name,lines[0]['net_bits'],lines[0]['moved'])
        assert all(x['turns'] in (3,7,11,13,17) for x in traces)
        # Only the first 32 regular outer observations, every one before j.
        # Subtract the common predicted value. Residuals are iid Gaussian by design.
        residuals=np.random.default_rng(s+1).normal(size=(len(e['j']),32))
        for amp in (1,3):
            ratio=amp*np.sqrt((residuals**2).mean(axis=1))
            choice=decision(e['delta']/ratio[:,None],table)
            calibrated=dict(e,guess=e['u']*ratio)
            rows.extend(summary(calibrated,choice,'outer_rms',tag+'_x'+str(amp),amp)[0])
        expanded=np.column_stack((e['delta'],e['fifth']))
        rows.extend(summary(e,decision(expanded,table),'extended',tag,price=np.r_[COST,.1])[0])
    save('attention',rows);save('paired',paired);save('examples',traces)
