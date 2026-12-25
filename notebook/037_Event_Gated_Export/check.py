"""Read paired January archives. No simulation or mutation of the originals."""
from pathlib import Path
import hashlib
from itertools import permutations
import json
import numpy as np
import pandas as pd

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
K=ROOT/'kernel_TO'
A=K/'outputs'/'threebody_probe'
OFF=A/'20260130_155130_992ff4c4'
ON=A/'20260130_155315_b755fe2a'
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def load_history():
    assert sha(OFF/'internal_history.npz')==sha(ON/'internal_history.npz')
    with np.load(OFF/'internal_history.npz',allow_pickle=False) as z:
        a=z['Z_total']
        norm=np.linalg.norm(a,axis=1)
        c=np.linalg.norm(z['Z_chiral'],axis=1)*.5
        macro=np.linalg.norm(z['Z_macro'],axis=1)
        np.testing.assert_allclose(z['Z_macro']+z['Z_chiral']*.5,a,rtol=0,atol=1e-15)
        q=z['phi_index']
        n=len(a)
        assert n==60000 and np.array_equal(q,np.arange(n)%12)
        stage=z['cycle_stage']
        crossed=stage[1:]!=stage[:-1]
        valid=(norm[1:]>=1e-10)&(norm[:-1]>=1e-10)
        turn=np.full(n-1,np.nan)
        x=a[1:][valid]/norm[1:][valid,None]
        y=a[:-1][valid]/norm[:-1][valid,None]
        turn[valid]=np.degrees(np.arccos(np.clip((x*y).sum(axis=1),-1,1)))
        return pd.DataFrame(dict(step=np.arange(1,n),t=z['t'][1:],q=q[1:],stage=stage[1:],stage_change=crossed,
                Z_norm=norm[1:],chiral=c[1:],macro=macro[1:],gate_open=valid,turn_deg=turn,
                event=crossed|(turn>15),omega_norm=z['kappa'][1:]))

def data(path,h):
    d=pd.read_csv(path/'seed_world.csv',float_precision='round_trip')
    assert len(d)==179997
    assert np.array_equal(d.body,np.tile([0,1,2],len(h)))
    for k,j in [('step','step'),('phi_index','q'),('cycle_stage','stage'),('event','event'),('t','t')]:
        assert np.array_equal(d[k],np.repeat(h[j].to_numpy(),3)),k
    np.testing.assert_array_equal(d.event_count,np.repeat(h.event.cumsum().to_numpy(),3))
    np.testing.assert_array_equal(d.gravity_on,(path==ON)&(d.event_count>=400))
    angle=np.degrees(np.arctan2(d.vy,d.vx))
    d['d6']=abs((angle+30)%60-30)
    d['d12']=abs((angle+15)%30-15)
    np.testing.assert_allclose(d.d6,np.degrees(d.sixray_dist_rad),atol=1e-10,rtol=0)
    d['aligned']=d.d6<=10
    # Additional readout defined only on reset rows. Preserve the emitted body labels.
    goal=30*d.phi_index+120*d.body
    d['target_err']=abs((angle-goal+180)%360-180).where(d.event==1)
    d['signed_err']=((angle-goal+180)%360-180).where(d.event==1)
    d['tilt_err']=np.degrees(np.arctan2(np.hypot(d.vz,d.vy*np.cos(np.radians(goal))-d.vx*np.sin(np.radians(goal))),
                           d.vx*np.cos(np.radians(goal))+d.vy*np.sin(np.radians(goal)))).where(d.event==1)
    assert (np.hypot(d.vx,d.vy)>0).all()
    d['extent']=d[['x','y','z']].abs().max(axis=1)
    d['speed']=np.linalg.norm(d[['vx','vy','vz']],axis=1)
    d['dv']=np.linalg.norm(d[['vx','vy','vz']].diff(3),axis=1)
    return d

def check():
    files=[next(HERE.glob('*.pdf'))]+[K/p for p in ['run_triocta_structural_3body_probe.py','triocta_probe_utils.py','analyze_threebody_probe.py','model_core.py']]
    for folder in (OFF,ON):
        files+=list(sorted(folder.glob('*.*')))+list((folder/'analysis').glob('summary*.json'))
    pd.DataFrame([(f.relative_to(ROOT).as_posix(),sha(f)) for f in files],columns=['file','sha256']).to_csv(HERE/'sources.csv',index=False)
    h=load_history()
    print('stage changes',h[h.stage_change].step.tolist()[:14],h.stage_change.sum(),'turns',(h.turn_deg>15).sum(),'overlap',((h.turn_deg>15)&h.stage_change).sum())
    print('events',h.event.sum(),'steps',h[h.event].step.min(),h[h.event].step.max(),'last valid pair',h[h.gate_open].step.max())
    print(h[(h.step>=767)&(h.step<=773)].to_string(index=False))
    print(h.tail(1).to_string(index=False))
    off,on=data(OFF,h),data(ON,h)
    pd.testing.assert_frame_equal(off.loc[off.step<400],on.loc[on.step<400],check_exact=True)
    np.testing.assert_array_equal(h.event,h.step<=770)
    assert off.extent.max()<=1 and off.d12.max()<1e-10
    assert (off.loc[off.event==1,'aligned']==(off.loc[off.event==1,'phi_index']%2==0)).all()
    bad=on.loc[on.extent>1]
    first=int(bad.step.min())
    print('box first, number of bad rows, bad steps, maximum',first,len(bad),bad.step.nunique(),on.extent.max())
    print('first bad',bad.iloc[0][['step','body','x','y','z','vx','vy','vz']].to_dict())
    print('largest change',on.loc[on.dv.idxmax(),['step','event','body','dv','extent','d6']].to_dict())
    print('largest event change',on.loc[on[on.event==1].dv.idxmax(),['step','event','body','dv','extent','d6']].to_dict())
    print('last aligned outside events',on[(on.event==0)&on.aligned].step.tolist()[:10])
    assert all(bad.groupby('step').size()==2)
    assert set(bad.body)=={0,2} and bad.step.nunique()==60000-first
    # Reconstruct only the first escaping coordinate from the preceding three-body state.
    prev=on[on.step==first-1]
    pos=prev[['x','y','z']].to_numpy()
    rel=pos[1:]-pos[0]
    acc=np.sum(rel[:,1]/(np.sum(rel**2,axis=1)+.01**2)**1.5)
    y=pos[0,1]+.05*prev.vy.iloc[0]+.5*.05**2*acc
    assert y>3 and np.isclose(2-y,bad.iloc[0].y,atol=1e-12,rtol=0)
    print('body 0 y before reflection, after one, after two',y,2-y,y-4)
    rows=[]
    for name,d in [('free',off[off.event==1]),('switched',on[(on.event==1)&(on.gravity_on==1)])]:
        for label,v in [('all',d),('even',d[d.phi_index%2==0]),('odd',d[d.phi_index%2==1])]:
            rows.append(dict(reset_group=name,sector=label,rows=len(v),six_ray=v.aligned.sum(),
                 assigned=(v.target_err<=10).sum(),any_twelve=(v.d12<=10).sum(),median_error_deg=v.target_err.median(),
                 assigned_3d=(v.tilt_err<=10).sum()))
    print(pd.DataFrame(rows).to_string(index=False))
    pd.DataFrame(rows).to_csv(HERE/'targets.csv',index=False)
    scored=on.loc[(on.event==1)&(on.gravity_on==1)]
    offsets=[]
    for shift in range(-5,7):
        err=abs((scored.signed_err-30*shift+180)%360-180)
        offsets.append(dict(offset_deg=30*shift,within_10=(err<=10).sum(),rows=len(err)))
    assert sum(r['within_10'] for r in offsets)==(scored.d12<=10).sum()
    pd.DataFrame(offsets).to_csv(HERE/'offsets.csv',index=False)
    # New diagnostic on unordered triples. The phase of the third harmonic
    # selects among four equally spaced template phases, provided it is defined.
    for name,d in [('free',off[off.event==1]),('gravity',scored)]:
        angles=np.arctan2(d.vy.to_numpy(),d.vx.to_numpy()).reshape(-1,3)
        tri=np.mean(np.exp(3j*angles),axis=1)
        weights=(tri[:,None]*np.conj([1,1j,-1,-1j])).real
        actual=d.phi_index.to_numpy()[::3]%4
        est=np.argmax(weights,axis=1)
        templates=actual[:,None]*30+np.arange(3)[None,:]*120
        # Separate shape check. A phase vote can succeed with overlapping headings.
        error=np.min([np.max(abs((np.degrees(angles)-templates[:,perm]+180)%360-180),axis=1)
                      for perm in permutations(range(3))],axis=0)
        best=np.sort(weights,axis=1)
        gap=best[:,-1]-best[:,-2]
        assert np.all(gap>1e-12)
        if name=='free':assert np.array_equal(actual,est)
        table=pd.DataFrame(dict(step=d.step.to_numpy()[::3],q_mod_4=actual,readout=est,match=actual==est,
                                magnitude=abs(tri),phase_deg=np.angle(tri,deg=True),margin=gap,max_error_best_permutation_deg=error))
        print(name,'all three within 10 degrees',int((error<=10).sum()),'also matching',int(((error<=10)&(actual==est)).sum()))
        table.to_csv(HERE/('triangle_'+name+'.csv'),index=False)
        print('template',name,len(est),'matches',sum(est==actual),'minimum margin',gap.min(),'minimum magnitude',abs(tri).min())
        print(pd.crosstab(actual,est))
        if name=='gravity':
            for i in range(4):print('score with template +',i,int(np.sum(est==(actual+i)%4)))
    print('last 300 valid angles',h.turn_deg.iloc[470:770].min(),h.turn_deg.iloc[470:770].max())
    print('tail fit',np.degrees(np.arccos((1+np.cos(np.pi/6))/2)))
    groups=[]
    for run,d in [('free',off),('switched',on)]:
        for name,mask in [('all',d.step>0),('events',d.event==1),('non_events',d.event==0),('gravity_off',d.gravity_on==0),('gravity_on',d.gravity_on==1),
                       ('gravity_events',(d.gravity_on==1)&(d.event==1)),('gravity_events_even',(d.gravity_on==1)&(d.event==1)&(d.phi_index%2==0)),
                       ('gravity_events_odd',(d.gravity_on==1)&(d.event==1)&(d.phi_index%2==1)),
                       ('gravity_events_before_exit',(d.gravity_on==1)&(d.event==1)&(d.step<first)),
                       ('non_events_before_exit',(d.event==0)&(d.step<first)),('from_first_exit',d.step>=first)]:
            g=d[mask]
            if len(g)==0:continue
            groups.append(dict(run=run,group=name,steps=g.step.nunique(),rows=len(g),aligned=g.aligned.sum(),fraction=g.aligned.mean(),
                 mean_d6=g.d6.mean(),max_d12=g.d12.max(),mean_speed=g.speed.mean(),max_dv=g.dv.max(),outside=(g.extent>1).sum()))
    out=pd.DataFrame(groups)
    print(out.to_string(index=False))
    out.to_csv(HERE/'groups.csv',index=False)
    win=(h.step<=max(first+4,780))|(h.step==59999)
    p=h[win].copy()
    for name,d in [('free',off),('switched',on)]:
        g=d.groupby('step').agg(align=('aligned','sum'),extent=('extent','max'),max_dv=('dv','max'))
        p=p.join(g.add_prefix(name+'_'),on='step')
    p.to_csv(HERE/'transition.csv',index=False)
    print('config',json.loads((ON/'config.json').read_text()))
    return h,off,on

if __name__=='__main__':check()
