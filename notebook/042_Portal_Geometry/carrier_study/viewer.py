"""Build a local, self-contained viewer. Embedded arrays are counts from the 96 recorded trials."""
from experiment import HERE
import numpy as np
import json
with np.load(HERE/'traces.npz') as f:
    signal=f['delta'][:,:,:,0]*f['params'][:,3,None,None]
assert signal.shape==(96,16,257)
def rounded(a):
    return np.vectorize(lambda x:float(f'{x:.7g}'))(a).tolist()
data=[]
for case in range(16):
    y=signal[:,case,:]
    counts=[]
    for p in range(9,15):
        f=10.**(-p)
        counts.append([(y>f).sum(axis=0).tolist(),(y< -f).sum(axis=0).tolist()])
    data.append(dict(median=rounded(np.median(y,axis=0)),lo=rounded(y.min(axis=0)),hi=rounded(y.max(axis=0)),counts=counts))
src=(HERE/'viewer.template').read_text(encoding='utf-8')
(HERE/'inspect.html').write_text(src.replace('/*DATA*/',json.dumps(data,separators=(',',':'))),encoding='utf-8')
