"""Break only the link between initial resonance and membership, within band.
Use the same occupied sites, noise schedule, drive, IDs, split and shuffle as placements.csv.
Changes in later positions are allowed. Runs are paired, not independent samples.
"""
import csv,sys
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB))
import seed_lab as lab
from unittest.mock import patch

def run():
    original=lab.starts()
    rows=[]
    with (LAB/'data/placements.csv').open() as f:
        cases=list(csv.DictReader(f))
    for row in cases:
        i,m=int(row['case']),int(row['shuffle'])
        rng=np.random.default_rng([39,i,m])
        inp=dict(original,r=original['r'].copy())
        b=inp['b'][i]
        train=lab.split(b)
        for band in range(4):
            for flag in [True,False]:
                ix=np.flatnonzero((b==band)&(train==flag))
                inp['r'][i,ix]=original['r'][i,rng.permutation(ix)]
                assert np.array_equal(np.sort(inp['r'][i,ix]),np.sort(original['r'][i,ix]))
        with patch.object(lab,'starts',return_value=inp):
            z=lab.seeds(dict(layout='shuffle',gate=300,shuffle=m,case=i),False)
        end=dict(zip(z['columns'],z['rows'][-1]))
        assert end['total_transfer']>0
        rows.append(dict(case=i,shuffle=m,final=row['final'],frozen=row['frozen'],
             scrambled=end['accuracy'],scrambled_frozen=end['frozen'],active=end['active_edges']))
    with (LAB/'data/origin_control.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
    for key in ('final','frozen','scrambled','scrambled_frozen'):
        a=np.array([float(r[key]) for r in rows]).reshape(12,6)
        print(key,'by group',a.mean(1),'overall',a.mean())

if __name__=='__main__':run()
