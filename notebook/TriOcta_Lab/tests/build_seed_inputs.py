"""Prepare fixed 3 x 40 collision starts from the verified notebook 038 excerpt."""
import sys
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB.parent/'038_SRG_Operators_and_Seeds'))
from collision_check import Field, merge

def prepare(s):
    fields=[]
    for i,(age,offset) in enumerate(zip([200,250,300],[(-10,-5),(-2,3),(5,10)])):
        f=Field(40,seed=s+31*i,spatial_offset=offset)
        f.evolve(age)
        fields.append(f)
    f=merge(merge(*fields[:2]),fields[2])
    # Keep the post-constructor RNG stream for every matched continuation.
    noise=np.array([np.random.normal(0,.01/(1+.01*t),f.positions.shape) for t in range(301,601)])
    return dict(x=f.positions,r=f.resonance,b=f.band_id,noise=noise,seed=s)

if __name__=='__main__':
    starts=[]
    for i in range(12):
        starts.append(prepare(42+100*i))
        print('Prepared',i+1,flush=True)
    np.savez_compressed(LAB/'data/seed_starts.npz',**{k:np.stack([s[k] for s in starts]) for k in starts[0]})
