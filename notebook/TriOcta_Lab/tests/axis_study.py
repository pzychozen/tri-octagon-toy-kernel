"""Matched restarts at sample 1899 of Research 032, g=.6668, epsilon=.0002."""
import csv,sys
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB))
from seed_lab import axis

def study():
    rows=[]
    for seed in range(400):
        d=axis({'seed':seed})
        tail=np.array(d['rows'])[-100:]
        item=dict(seed=seed,velocity=tail[-1,1],graph_median=np.median(tail[:,-3]),
            half_median=np.median(tail[:,-2]),kick_max=tail[:,-1].max(),graph_max=tail[:,-3].max())
        for name,v in d['variants'].items():
            for key in ['one','two','error']:
                item[name+'_'+key]=v[key]
        rows.append(item)
        if (seed+1)%50==0:print(seed+1,flush=True)
    with (LAB/'data/axis_study.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)

if __name__=='__main__':study()
