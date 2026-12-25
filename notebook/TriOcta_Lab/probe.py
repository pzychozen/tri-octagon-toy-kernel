"""Immutable January archive and read-only inputs to the browser receiver."""
from functools import lru_cache
from pathlib import Path
import numpy as np

@lru_cache(maxsize=1)
def january():
    with np.load(Path(__file__).resolve().parent/'data'/'probe.npz',allow_pickle=False) as f:
        a=f['rows']
    a.flags.writeable=False
    return a

def channels():
    a=january()
    values=np.array([a[:,0],a[:,6],a[:,7],a[:,8],a[:,9],np.linalg.norm(a[:,3:6],axis=1)])
    return values,dict(seed=1234,g=.2,eps=.05,k3_scale=1.,z_alpha=1.,z_beta=.5,dt=.05,steps=len(a))

def recording(runs,name):
    if name=='january':return january().tobytes()
    from observations import source
    from ordering import recording as observations
    import re
    if not isinstance(name,str) or not re.fullmatch(r'\d{8}-\d{6}-[0-9a-f]{6}',name):
        raise ValueError('Choose a complete, shared recording.')
    folder=source(runs,name)
    series,_=observations(folder)
    n=series.shape[1]
    with np.load(folder/'history.npz',allow_pickle=False) as f:
        core=np.column_stack([series[0],f['phi_index'][:n],f['cycle_stage'][:n],f['Z_vec'][:n],series[1:5].T])
    if n<2 or not np.isfinite(core).all() or (np.diff(core[:,0])<=0).any():
        raise ValueError('This run needs at least two usable samples with increasing time.')
    return january()[0,10:28].tobytes()+np.ascontiguousarray(core,dtype='<f8').tobytes()
