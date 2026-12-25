"""Package full-precision January inputs for offline playback. Originals stay read-only."""
import csv
import hashlib
from pathlib import Path
import numpy as np
import pandas as pd

LAB=Path(__file__).resolve().parents[1]
ROOT=LAB.parents[2]
META=LAB.parent/'037_Event_Gated_Export'/'sources.csv'
RUNS=['20260130_155130_992ff4c4','20260130_155315_b755fe2a']
def build():
    with META.open() as f:
        digests={r['file']:r['sha256'] for r in csv.DictReader(f)}
    def original(run,name):
        path='kernel_TO/outputs/threebody_probe/'+run+'/'+name
        assert hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digests[path]
        return ROOT/path
    hist=[original(run,'internal_history.npz') for run in RUNS]
    assert hist[0].read_bytes()==hist[1].read_bytes()
    with np.load(hist[0],allow_pickle=False) as h:
        P=np.array([a*b.conjugate()*c for a,b,c in h['Omega']])
        core=np.column_stack([h['t'],h['phi_index'],h['cycle_stage'],h['Z_total'],P.imag,P.real,
                              .5*np.linalg.norm(h['Z_chiral'],axis=1),np.linalg.norm(h['Z_macro'],axis=1)])
        rng=np.random.default_rng(1234)
        phases=rng.uniform(0,2*np.pi,3)
        np.testing.assert_allclose(np.exp(1j*phases),h['Omega'][0],atol=1e-14)
        X=rng.uniform(-.15,.15,(3,3))
        theta=2*np.pi*np.arange(3)/3
        V=.2*np.column_stack([np.cos(theta),np.sin(theta),np.zeros(3)])
    n=len(core)
    assert n==60000
    data=[core]
    for run in RUNS:
        r=pd.read_csv(original(run,'seed_world.csv'),float_precision='round_trip')
        assert np.array_equal(r.step,np.repeat(np.arange(1,n),3))
        assert np.array_equal(r.body,np.tile(np.arange(3),n-1))
        world=r[['x','y','z','vx','vy','vz']].to_numpy().reshape(n-1,18)
        np.testing.assert_allclose(world[0].reshape(3,6)[:,:3],X+.05*world[0].reshape(3,6)[:,3:],rtol=0,atol=1e-15)
        # Step 0 is only the initializer for fresh replays. Recorded playback starts at 1.
        data.append(np.vstack([np.column_stack([X,V]).ravel(),world]))
    rows=np.ascontiguousarray(np.column_stack(data),dtype='<f8')
    assert rows.shape==(60000,46) and np.isfinite(rows).all()
    np.savez_compressed(LAB/'data'/'probe.npz',rows=rows)
    print('Packed',rows.shape,'including unplotted initial conditions.')
if __name__=='__main__':build()
