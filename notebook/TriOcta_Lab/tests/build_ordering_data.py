"""One-time packaging of read-only samples. The application never imports notebook code."""
import csv
import gzip
import hashlib
import json
from pathlib import Path
import sys
import numpy as np

LAB=Path(__file__).resolve().parents[1]
STUDY=LAB.parent/'036_Temporal_Ordering'
DATA=LAB/'data'/'ordering'
sys.path.insert(0,str(STUDY))
from archive import src, data, RUN
from controls import history, signals

def build():
    DATA.mkdir(exist_ok=True,parents=True)
    digest=hashlib.sha256(src('rows.csv').read_bytes()).hexdigest()
    assert digest=='92b488ef0b0e9f7107cf063afd9b6155db5c381e487d15a06f70692d0557eacf'
    cells=[]
    for row in csv.DictReader((STUDY/'cells.csv').open()):
        c={k:float(v) if v else None for k,v in row.items()}
        assert c['point']==len(cells)
        cells.append(dict(**c,seeds=[]))
    def num(x):
        return float(x) if x and np.isfinite(float(x)) else None
    for r in data():
        c=cells[int(r['point_index'])]
        assert all(c[k]==float(r[k]) for k in ('eps','g','k3_scale'))
        c['seeds'].append([int(r['seed']),int(r['is_stable']=='True'),num(r['tJ_settle']),num(r['tZ_settle']),num(r['first_bad_i'])])
    assert len(cells)==1089 and all(sorted(x[0] for x in c['seeds'])==list(range(1,33)) for c in cells)
    out=dict(id=RUN,sha256=digest,metadata=json.loads(src('meta.json').read_text()),cells=cells)
    (DATA/'atlas.json.gz').write_bytes(gzip.compress(json.dumps(out,allow_nan=False,separators=(',',':')).encode(),mtime=0))
    # Save the two Cartesian quadratures and the norms, including the initial empty vectors.
    samples=[]
    for g in (.1,.15,.2):
        for k in (.8,1.,1.2):
            for seed in range(1,9):
                h=history(k,seed,g,n=600)
                j,z=signals(h)
                real=np.array([(v[0]*v[1].conjugate()*v[2]).real for v in h['Omega']])
                norm=lambda name:np.linalg.norm(h[name],axis=1)
                samples.append([h['t'],j,real,.5*norm('Z_chiral'),norm('Z_macro'),z])
    np.savez_compressed(DATA/'controls.npz',channels=np.array(samples))
    print(len(cells),'points,',len(samples),'control recordings')
if __name__=='__main__':build()
