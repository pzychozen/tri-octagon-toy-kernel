"""Offline archive, first-exit, velocity and dual detector regression checks."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from catalog import validate
from sims import REFERENCE, recorded_cases, confirmations, query, save

notebook = root.parent / "032_Plasticity_and_Stability"
for path in REFERENCE.glob("plasticity_*.csv"):
    assert path.read_bytes()==(notebook/(path.stem+"(1).csv")).read_bytes()
cases=recorded_cases()
doc=json.loads((REFERENCE/"sims.json").read_text())
assert len(cases)==len(doc["rows"])==7600
assert np.load(REFERENCE/"coherence.npy",mmap_mode="r").shape==(7600,2000)
for (p,old),r in zip(cases,doc["rows"]):
    assert all(p[k]==r[k] for k in ("eps","g","seed"))
    assert r["radius_count"]==int(round(float(old["z_radius_finite_frac"])*2000))
    assert np.isclose(float(old["vrec_plateau_median"]),r["plateau"],rtol=1e-9,atol=1e-10)
    for s in ["8","9"]:
        assert int(old["n_vrec_ge_0."+s])==r["hits0"+s]
        assert round(float(old["t_last_vrec_ge_0."+s])/p["dt"])==r["last0"+s]
print("All 7,600 case keys and six recorded measurements agree")

# Low values at t=0, strict comparison, gaps, censoring and end inclusion.
wave=np.array([[.1,.2,.3,1],[.5,.3,.3,.2],[.2,np.nan,.1,.1],[.6,.3,.3,.4]])
limit=np.array([4,4,1,2])
for dwell,expected in [(1,[0,1,0,1]),(2,[1,2,4,4]),(3,[2,3,4,4]),(4,[4]*4),(5,[4]*4)]:
    np.testing.assert_array_equal(confirmations(wave,limit,.5,dwell),expected)
zoom=query(REFERENCE,{})["rows"]
assert len(zoom)==3200 and len(query(REFERENCE,dict(grid="focus"))["rows"])==1000
assert sum(r["coherence_exit"]==7 for r in zoom[:400])==115
assert sum(7<r["coherence_exit"]<2000 for r in zoom[:400])==26
assert sum(r["radius_exit"]<r["omega_exit"] for r in doc["rows"])==5005
assert all(r["joint_exit"]==min(r[k] for k in ("omega_exit","phase_exit","radius_exit","coherence_exit")) for r in zoom)
partial=next(r for r in zoom if r["g"]==.667 and r["seed"]==1)
assert (partial["last08"],partial["radius_exit"],partial["omega_exit"])==(1809,1810,1811)
series=query(REFERENCE,dict(trace=True,**partial))["series"]
assert series["S"][1810] is not None and series["radius"][1810] is None and series["S"][1811] is None
json.dumps(series,allow_nan=False)
print("Exit ordering, censoring and dwell checks passed")

for seed,g,eps,name in [(24,.6668,.0002,"seed24_probe"),(62,.6668,.0002,"seed62_probe"),
                        (308,.667,.0005,"seed308_exception")]:
    trace=query(REFERENCE,dict(trace=True,g=g,eps=eps,seed=seed))
    a={k:np.array(v,dtype=float) for k,v in trace["series"].items()}
    ref=np.genfromtxt(notebook/(name+".csv"),delimiter=",",names=True,deletechars="")
    for k in ("S","v","dZ","dphi","I1","I2","I3","center"):
        np.testing.assert_allclose(a[k],ref[k],atol=1e-11,rtol=1e-10)
    for x,lab in (("1.0","1"),("1.5","15")):
        for prefix in ("","Y"):
            for face in ("A","B"):
                np.testing.assert_allclose(a[prefix+face+lab],ref[prefix+face+x],atol=1e-11,rtol=1e-10)
    np.testing.assert_allclose(a["v"]**2,a["dZ"]**2+a["dphi"]**2+a["corridor"]**2,atol=1e-12)
    np.testing.assert_allclose(a["diff15"],0,atol=1e-14)
    np.testing.assert_allclose(a["A1"]+a["B1"]+a["center"],1,atol=1e-13)
    np.testing.assert_allclose(a["mean15"],a["A15"],atol=1e-14)
    if seed==24:
        assert a["tv1"][-1]>.89 and a["tv2"][-1]<.0004
        assert a["v"][1006]>.8>a["v"][1007]
    if seed==62:
        assert not (a["v"]>=.8).any()
    if seed==308:
        assert np.hypot(a["dZ"][-1],a["corridor"][-1])>.8 and a["dphi"][-1]<.003
    print("Matched full notebook trace for seed",seed)

for bad in (dict(steps=1),dict(g=[.6,.6]),dict(seed_hi=20000),dict(steps=50000,seed_hi=600)):
    try:
        validate("sims_ensemble",bad)
        raise AssertionError(bad)
    except ValueError:
        pass
with TemporaryDirectory(prefix="tri_sims_") as tmp:
    path=Path(tmp)
    save(validate("sims_ensemble",dict(g=[.68],steps=2,seed_hi=0)),path)
    r=query(path,dict(dwell=8))["rows"][0]
    assert r["coherence_exit"]==2
    trace=query(path,dict(trace=True,**r))
    assert trace["series"]["tv2"]==[None,None]
print("Custom sweep and short replay passed")
