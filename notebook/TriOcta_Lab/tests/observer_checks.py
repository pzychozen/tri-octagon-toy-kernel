"""Offline numerical checks against raw v4.0 records and notebook 029."""
import csv
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

import numpy as np

os.environ["MPLBACKEND"]="Agg"
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from catalog import validate
from observations import A, B, PHASE, fields, optics, persistence, read_history, read_returns, source, spectrum, counts
from v40.rsb_model import RSBModel, RSBParams

study=ROOT.parent/"029_Dual_Tetra_Color"
saved=source(ROOT/"runs","20261224-075609-de3726")
def fingerprint():
    return {f.name:hashlib.sha256(f.read_bytes()).digest() for f in saved.iterdir() if f.is_file()}
before=fingerprint()
def close(a,b):
    np.testing.assert_allclose(a,b,rtol=0,atol=1e-13)

np.testing.assert_array_equal(A,-B)
close(PHASE[:,0],[0,2*np.pi/3,-2*np.pi/3])
nm,xyz=spectrum()
close(xyz[:,1].sum(),1)
np.testing.assert_array_equal(nm,np.arange(360,831))
assert len(optics()["lookup"])==2001
samples,t,x,skipped=read_history(saved)
assert not skipped and len(t)==5000
intensity,color=fields(x,1)
ref=2*np.cross(x.real,x.imag).sum(axis=1)/np.sqrt(3)
close(ref,intensity[:,0]-intensity[:,1])
close(intensity.sum(axis=1)+abs(x.sum(axis=1))**2/3,1)
close(fields(x.conj(),1)[1],color[:,::-1])
close(fields(x*np.exp(.82j),1)[1],color)
close(fields(abs(x),1)[1][:,0],fields(abs(x),1)[1][:,1])
close(fields(x,0)[1][:,0],fields(x,0)[1][:,1])
close(fields(x,1.5)[0][:,0],fields(x,1.5)[0][:,1])
close(fields(x,-1)[1],color[:,::-1])
for offset in (-2.6,.15,1,1.5,2.6):
    for j,sign in enumerate([1,-1]):
        phase=sign*offset*PHASE[:,0,None]*550/nm
        y=abs(x[::137]@np.exp(-1j*phase))**2/3
        close(fields(x[::137],offset)[1][:,j],y@xyz)
dy=color[:,0,1]-color[:,1,1]
assert abs(dy).argmax()==7
assert counts(ref,dy,1e-6)==(156,455,0)
assert counts(ref,dy,.001)[1]==0
assert counts(ref,dy,1)==(0,0,0)
assert np.flatnonzero((abs(ref)>1e-6)&(abs(dy)>1e-6)&(dy*ref<0))[0]==150
result=read_returns(saved)
with np.load(saved/"rsb.npz",allow_pickle=False) as z:
    model=RSBModel(RSBParams())
    out=np.array([model._apply_channel_recursion(row) for row in z["psi"]])
for j,key in enumerate(["long","short"],1):
    power=(abs(out[:,j])**2).sum(axis=(1,2))
    close(power,result[key+"_without_cross"]+result[key+"_cross"])
    close(power,result[key+"_actual"])
if study.is_dir():
    tab=np.loadtxt(study/"tetra_observations.csv",delimiter=",",skiprows=1)
    close(tab[:,3:5],intensity)
    close(tab[:,6:8],color[:,:,1])
    close(tab[:,8:],(color[:,:,:2]/color.sum(axis=2,keepdims=True)).reshape(-1,4))
    close(np.loadtxt(study/"return_interference.csv",delimiter=",",skiprows=1),np.column_stack(list(result.values())))
    print("Matched notebook 029 for all optical and return samples.")
for bad in [dict(source="../other"),dict(stride=0),dict(threshold=0),dict(offsets=[]),dict(offsets=[2.61]),dict(offsets=[0]*25)]:
    try: validate("persistence",bad)
    except ValueError: pass
    else: raise AssertionError(bad)
with tempfile.TemporaryDirectory() as temp:
    base=Path(temp)
    case=base/"20261224-000000-123abc"
    case.mkdir()
    (case/"config.json").write_text(json.dumps(dict(key="live")))
    (case/"result.json").write_text(json.dumps(dict(summary=dict(finite_samples=4))))
    try: source(base,case.name)
    except ValueError: pass
    else: raise AssertionError("Accepted an incomplete state")
    (case/"status.txt").write_text("complete")
    np.savez(case/"history.npz",Omega=np.array([x[0],x[0]*0,x[1]*1e250,x[2]*1e-240,x[2]*np.nan]),t=np.arange(5))
    i,_,scaled,bad=read_history(case)
    assert bad==1 and i.tolist()==[0,2,3]
    close(scaled,x[:3])
    assert read_returns(case) is None
    scan=base/"result"
    scan.mkdir()
    persistence(validate("persistence",dict(offsets=[0.,1.],stride=2,threshold=1)),base,scan)
    assert not (scan/"return_interference.csv").exists()
    with (scan/"summary.csv").open() as f:
        rows=list(csv.DictReader(f))
        assert len(rows)==2 and all(r["eligible"]=="0" and r["weak_reference"]=="2" for r in rows)
assert before==fingerprint()
print("All observer checks passed. Saved input files unchanged.")
