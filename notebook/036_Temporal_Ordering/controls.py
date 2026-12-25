"""Timing controls on unchanged histories. Files under kernel_TO are read only."""
from archive import ROOT,SRC,HERE,data,summary,save
import sys
import numpy as np
# The historical diagnostics import flat names. The current core is a package.
# Bind the imports in this short-lived process only.
sys.path.insert(0,str(ROOT))
from kernel_TO import constants_selector, model_core, definitions
for module in (constants_selector,model_core,definitions):
    sys.modules[module.__name__.split('.')[-1]]=module
from kernel_TO import rgd_connection_diagnostics as old
def history(k,seed,g=.1,eps=.02,n=300,dt=.05):
    return old.run_history(eps=eps,g=g,k3_scale=k,n_steps=n,dt=dt,seed=seed)
def signals(h):
    J=definitions.compute_jeff_series(h)
    Z=np.linalg.norm(h['Z_total'],axis=1)
    return J,Z
def reported(x,t):
    return old._first_settle_time_var(x,t)


from collections import defaultdict
from numpy.lib.stride_tricks import sliding_window_view as windows
import math

def v5(x,method):
    # Keep the historical boundary treatment and hold. Change one arithmetic operation.
    w=30;hold=7
    A=windows(np.pad(x,(15,14)),w)
    v=old._rolling_var(x,w) if method=='old' else A.var(axis=1)
    cut=2*np.median(v[-60:])+1e-20
    hit=(v[:-hold]<=cut)&(windows(v,hold)[:-1].mean(axis=1)<=cut)
    return (np.argmax(hit)*.05 if hit.any() else np.nan),cut
def trail(x,rule,delta=None):
    # New controls. With m=6 there are seven endpoint tests.
    v=windows(x,30).var(axis=1)
    if delta is None:delta=2*np.median(v[-60:])+1e-20
    ok=v<delta
    test=windows(ok,7).all(axis=1) if rule=='hold' else np.logical_and.accumulate(ok[::-1])[::-1]
    return (29+np.argmax(test))*.05 if test.any() else np.nan
def stamp(x):return '' if not np.isfinite(x) else round(float(x),5)
def match_archive():
    records=[]
    for row in data():
        if float(row['eps'])!=.02 or float(row['g'])!=.1 or int(row['seed'])>8:continue
        k=float(row['k3_scale']);seed=int(row['seed'])
        if k not in (.5,.875,1.25):continue
        h=history(k,seed)
        j,z=signals(h)
        times=[reported(x,h['t']) for x in (j,z)]
        assert np.allclose([np.mean(j[-60:]),np.mean(z[-60:])],[float(row['J_final']),float(row['Znorm_final'])],atol=1e-10,rtol=1e-10)
        records.append(dict(k3_scale=k,seed=seed,archive_J=stamp(float(row['tJ_settle'])),local_J=stamp(times[0]),
                            archive_Z=stamp(float(row['tZ_settle'])),local_Z=stamp(times[1])))
    assert len(records)==24
    print('24 archive checks, exact step matches J,Z',*[sum(r['archive_'+x]==r['local_'+x] for r in records) for x in 'JZ'])
    save('replay.csv',records)
def main():
    match_archive()
    results=[];stats=defaultdict(list);totals=defaultdict(int);horizons=defaultdict(list)
    lengths=[];matches=[];fixed=defaultdict(list);split=defaultdict(list);split_rows=[]
    bounds=[]
    for g in (.1,.15,.2):
        for k in (.8,1.,1.2):
            for seed in range(1,9):
                h=history(k,seed,g,n=600)
                J,Z=signals(h);T=h['t']
                j,z,t=J[:300],Z[:300],T[:300]
                macro,chiral=[np.linalg.norm(h[key][:300],axis=1) for key in ('Z_macro','Z_chiral')]
                tj,tz=reported(j,t),reported(z,t)
                assert all(abs(v5(x,'old')[0]-y)<1.e-10 for x,y in [(j,tj),(z,tz)])
                bounds.append([np.max(np.abs(z[240:]-macro[240:])/macro[240:]),v5(j,'old')[1],v5(j,'centered')[1]])
                def record(name,a,b):
                    totals[name]+=1
                    if np.isfinite(a) and np.isfinite(b):stats[name].append((round(a,6),round(b,6)))
                    results.append(dict(g=g,k3_scale=k,seed=seed,method=name,J=stamp(a),comparison=stamp(b),
                                        delay=stamp(a-b)))
                record('v5',tj,tz)
                # Common phase shift of the saved state only. Keep the clock fixed.
                om=h['Omega'][:300]
                c=np.cross(om.real,om.imag)
                # At sample 0 the stored observer vectors have not been computed yet.
                assert np.all(h['Z_chiral'][0]==0) and np.all(h['Z_total'][0]==0)
                assert np.allclose(c[1:],h['Z_chiral'][1:300],rtol=0,atol=1e-13)
                quarter=1j*om
                assert np.allclose(c,np.cross(quarter.real,quarter.imag),rtol=0,atol=1e-13)
                prod=om[:,0]*om[:,1].conj()*om[:,2]
                quadrature=definitions.compute_jeff_series({'Omega':quarter})
                assert np.allclose(quadrature,prod.real,rtol=0,atol=1e-13)
                record('v5_quarter_turn_J',reported(quadrature,t),tz)
                record('v5_triple_modulus',reported(np.abs(prod),t),tz)
                record('v5_macro_only',tj,reported(macro,t))
                record('v5_chiral_only',tj,reported(.5*chiral,t))
                record('v5_chiral_unweighted',tj,reported(chiral,t))
                assert np.allclose(z,np.linalg.norm(h['Z_macro'][:300]+.5*h['Z_chiral'][:300],axis=1))
                matches.append(dict(eps=.02,g=g,k3_scale=k,seed=seed,
                    chiral=stamp(reported(.5*chiral,t)),J=stamp(tj),macro=stamp(reported(macro,t)),total=stamp(tz),
                    max_tail_rel_gap=bounds[-1][0],v5_cut_J=bounds[-1][1],centered_cut_J=bounds[-1][2]))
                record('v5_signed_axial',tj,reported(h['Z_total'][:300,2],t))
                record('v5_centered_variance',v5(j,'centered')[0],v5(z,'centered')[0])
                for rule in ('hold','suffix'):
                    record('trailing_relative_'+rule,trail(j,rule),trail(z,rule))
                    for delta in (1e-6,1e-8,1e-10,1e-12):
                        record('trailing_'+str(delta)+'_'+rule,trail(j,rule,delta),trail(z,rule,delta))
                if g==.1:
                    for n in (150,200,250,300,350,400,500,600):
                        tm=T[:n]
                        times=[reported(x,tm) for x in (J[:n],Z[:n])]
                        if n==200:
                            for w in (20,30):
                                for tail in (50,60):
                                    pair=[old._first_settle_time_var(x,tm,win_frac=w/n,tail_frac=tail/n)
                                          for x in (J[:n],Z[:n])]
                                    split[w,tail].append(tuple(map(stamp,pair)))
                                    split_rows.append(dict(w=w,hold=w//4,tail=tail,g=g,k3_scale=k,seed=seed,
                                                           J=stamp(pair[0]),total=stamp(pair[1]),delay=stamp(pair[0]-pair[1])))
                        held=[old._first_settle_time_var(x,tm,win_frac=30/n,tail_frac=60/n) for x in (J[:n],Z[:n])]
                        horizons[n].append(times);fixed[n].append(held)
                        lengths.append(dict(g=g,k3_scale=k,seed=seed,n_samples=n,J=stamp(times[0]),total=stamp(times[1]),fixed_J=stamp(held[0]),fixed_total=stamp(held[1])))
    save('components.csv',matches)
    save('length_pairs.csv',lengths)
    save('split200_pairs.csv',split_rows)
    save('split200.csv',[dict(w=w,hold=w//4,tail=tail,**summary(pairs)) for (w,tail),pairs in split.items()])
    print('Chiral below J, total equal macro',sum(m['chiral']<m['J'] for m in matches),sum(m['total']==m['macro'] for m in matches))
    print('Max relative difference of total and macro norms on last 60',np.max(bounds,axis=0))
    save('local_pairs.csv',results)
    table=[]
    for name,n in totals.items():
        s=summary(stats[name])
        table.append(dict(method=name,attempted=n,**s))
        print(name,*[None if x is None else round(float(x),5) for x in s.values()])
    save('control_summary.csv',table)
    table=[]
    for n,pairs in horizons.items():
        t=np.arange(n)*.05
        bare=np.exp(-.577*t)
        phased=bare*np.abs(np.cos(np.arange(n)*np.pi/2-3*.244))
        s=summary([(stamp(j),stamp(z)) for j,z in pairs if np.isfinite(j) and np.isfinite(z)])
        v=dict(n_samples=n,dt=.05,duration=n*.05,exp_only=stamp(reported(bare,t)),
               exp_cos=stamp(reported(phased,t)),**s)
        held=summary([(stamp(j),stamp(z)) for j,z in fixed[n] if np.isfinite(j) and np.isfinite(z)])
        v.update({'fixed_'+k:v for k,v in held.items()})
        table.append(v)
        print('horizon',n,v['exp_only'],v['exp_cos'],s['mean_J'],s['mean_Z'],s['J_first'],s['ties'],s['Z_first'])
    save('horizons.csv',table)
    bare=np.exp(-.577*np.arange(300)*.05)
    rv=old._rolling_var(bare,30)
    print('exp median index pair',240+np.argsort(rv[-60:])[29:31], 'ratio at 255,256',rv[255:257]/np.median(rv[-60:]))
    print('exp rolling mean test 255,256',[np.mean(rv[i:i+7])/np.median(rv[-60:]) for i in [255,256]])
    print('Focused g=.10')
    for k in [.8,1.,1.2]:
        sub=[(r['J'],r['comparison']) for r in results if r['g']==.1 and r['k3_scale']==k and r['method']=='v5']
        print(k,summary(sub))
if __name__=='__main__':main()
