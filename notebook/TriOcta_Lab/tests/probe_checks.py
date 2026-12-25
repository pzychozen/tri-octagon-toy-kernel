"""Archive identity and independent first-lost-orientation check before wall contact."""
from pathlib import Path
import hashlib
import sys
import csv
import numpy as np
import pandas as pd
from scipy.integrate import solve_ivp

LAB=Path(__file__).resolve().parents[1]
ROOT=LAB.parents[2]
sys.path.insert(0,str(LAB))
import probe
import ordering

a=probe.january()
assert a.shape==(60000,46)
with (LAB.parent/'037_Event_Gated_Export'/'sources.csv').open() as f:
    hashes={r['file']:r['sha256'] for r in csv.DictReader(f)}
for j,run in enumerate(['20260130_155130_992ff4c4','20260130_155315_b755fe2a']):
    here=ROOT/'kernel_TO'/'outputs'/'threebody_probe'/run
    for name in ('seed_world.csv','internal_history.npz'):
        path=here/name
        assert hashlib.sha256(path.read_bytes()).hexdigest()==hashes[path.relative_to(ROOT).as_posix()]
    raw=pd.read_csv(here/'seed_world.csv',float_precision='round_trip')
    np.testing.assert_array_equal(raw[['x','y','z','vx','vy','vz']].to_numpy().reshape(-1,18),a[1:,10+18*j:28+18*j])
    with np.load(here/'internal_history.npz',allow_pickle=False) as h:
        np.testing.assert_array_equal(a[:,:6],np.column_stack([h['t'],h['phi_index'],h['cycle_stage'],h['Z_total']]))
    np.testing.assert_array_equal(raw.event.to_numpy(),raw.step<=770)
    np.testing.assert_array_equal(raw.gravity_on.to_numpy(),(raw.step>=400)&(j==1))

link=ordering.query(LAB/'runs',{'source':'january','n':1200,'pinned':True,'window':30,'tail':60,'hold':7})
np.testing.assert_allclose(link['signals']['Z'],np.linalg.norm(a[:1200,3:6],axis=1))
name='20261224-075609-de3726'
saved=LAB/'runs'/name/'history.npz'
before=hashlib.sha256(saved.read_bytes()).digest()
live=np.frombuffer(probe.recording(LAB/'runs',name),dtype='<f8')[18:].reshape(-1,10)
with np.load(saved,allow_pickle=False) as h:
    np.testing.assert_array_equal(live[:,:6],np.column_stack([h['t'],h['phi_index'],h['cycle_stage'],h['Z_vec']]))
assert hashlib.sha256(saved.read_bytes()).digest()==before
print('Archive pair and live input verified. Original hashes unchanged.')

# Independent continuous integration from archive row 770. No wall model is needed
# on the interval checked below, because all coordinates stay strictly inside.
def rhs(t,s):
    v=s.reshape(3,6)
    p=v[:,:3]
    rel=p[None,:,:]-p[:,None,:]
    acc=np.sum(rel/(np.sum(rel**2,axis=2,keepdims=True)+.01**2)**1.5,axis=1)
    return np.column_stack([v[:,3:],acc]).ravel()

def margin(t,s):
    v=s.reshape(3,6)
    az=v[:,3]+1j*v[:,4]
    assert np.min(abs(az))>1e-12
    vote=np.mean((az/abs(az))**3)
    # q=2. Its target is -1. Crossing either diagonal leaves its class.
    return -vote.real-abs(vote.imag)

margin.direction=-1
r0=a[770,28:].copy()
assert a[770,1]==2 and margin(0,r0)>0
results=[]
for max_step in (5e-4,1e-4):
    sol=solve_ivp(rhs,(0,.1),r0,events=margin,method='DOP853',max_step=max_step,rtol=2e-12,atol=1e-13)
    assert sol.success and len(sol.t_events[0])
    bound=np.max(np.abs(sol.y.reshape(3,6,-1)[:,:3,:]))
    print('Step cap',max_step,'loss',sol.t_events[0][0],'max sampled coordinate',bound)
    assert bound<.99
    results.append(sol.t_events[0][0])
assert abs(results[0]-results[1])<1e-9
assert .09152<results[1]<.09153
print('Independent first-loss check passed.')
