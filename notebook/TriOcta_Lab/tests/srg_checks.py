"""Compare the instrumented transfer with matrix products and the 030 notebook."""
import csv
import json
from pathlib import Path
import sys
import tempfile
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from srg_replay import replay, save
from catalog import catalog

def close(a,b,atol=3e-13):
    np.testing.assert_allclose(a,b,atol=atol,rtol=0)

# Direct operator in the printed basis. The flip pairs (0,3), (1,4), (2,5).
eye=np.eye(6)
p=np.kron(np.eye(2),np.ones((3,3))/3)
compress=.382*eye+.618*p
phase=np.diag(np.exp(-2j*np.pi*(np.tile(np.arange(3),2)/3 + .244*np.repeat([1,-1],3))))
reinforce=np.exp(.577)*p+np.exp(-.423)*(eye-p)
mix=np.cos(.244*np.pi)*eye-1j*np.sin(.244*np.pi)*np.roll(eye,3,axis=1)
d=.382**2*np.exp(.577-2*.423)
spec=catalog()["srg"]
for seed,launch in enumerate(spec["choices"]["launch"]):
    for h,sector in enumerate(spec["choices"]["sector"]):
        params=dict(launch=launch,sector=sector,steps=120,half_life=3.5)
        data=replay(params)
        if seed<3:
            start=eye[3*h+seed]
        else:
            f=np.exp(2j*np.pi*[0,-1,1][seed-3]*np.arange(3)/3)/np.sqrt(3)
            start=np.kron(np.eye(2)[h],f)
        for mode,flip in (("off",eye),("on",mix)):
            t=data[mode]
            measured=np.array(t["real"])+1j*np.array(t["imag"])
            raw=[start]
            for n in range(params["steps"]):
                for op in (compress,flip,phase,reinforce):
                    raw.append(op@raw[-1])
            magnitude=np.linalg.norm(raw,axis=1)
            close(np.array(t["norm"])/magnitude,1)
            close((measured-raw)/magnitude[:,None],0)
            close(np.array(t["norm"])[::12]/d**np.arange(41),1)
            unit=np.array(raw)/magnitude[:,None]
            close(abs(unit)**2,t["weight"])
            close(np.sum(t["weight"],axis=1),1)
            close(np.sum(t["modes"],axis=1),1)
            close(np.array(t["modes"])[:,0],np.linalg.norm(unit@p,axis=1)**2)
            close(np.array(t["weight"])[2::4],np.array(t["weight"])[3::4])
            close(np.array(t["corridor"])[::12],np.tile(t["corridor"][0],(41,1)))
            if mode=="off":close(np.array(t["helicity"])[:,h],1)
            if seed==3:
                close(np.array(t["modes"])[::4],np.eye(3)[-np.arange(121)%3])
            assert t["memory"][0]==0
            a=2**(-1/3.5)
            close(t["memory"][1:],np.array(t["memory"][:-1])*a+(1-a)*np.array(t["modes"])[4::4,0])
        for k in ("corridor","norm","modes","memory"):
            close(data["on"][k],data["off"][k])
        other=replay(params|dict(half_life=.25))
        for k in ("real","imag","weight"):
            np.testing.assert_array_equal(other["on"][k],data["on"][k])
print("All 12 starts × 2 controls × 120 steps match independent stage matrices.")

reference=ROOT.parent/"030_Recursive_Engines_and_Qutrip"/"transfer_check.csv"
if reference.exists():
    with reference.open(encoding="utf8") as f:
        for row in csv.DictReader(f):
            data=replay(dict(launch="Balanced" if row["initial"]=="balanced" else "Corridor 0",steps=6))
            trace=data["on" if float(row["flip_beta_rad"]) else "off"]
            i=int(row["transfer_step"])*4
            expected=[float(v) for v in list(row.values())[3:]]
            close([trace["norm"][i],*trace["weight"][i],trace["helicity"][i][0],
                   *trace["corridor"][i],*trace["modes"][i]],expected,1e-13)
    print("All 28 notebook rows match.")

for bad in [dict(steps=2),dict(steps=121),dict(steps=7.5),dict(launch="Other"),dict(sector=0),dict(half_life=0),
            dict(half_life=121),dict(half_life=float("nan")),dict(extra=True)]:
    try: replay(bad)
    except ValueError: pass
    else: raise AssertionError(bad)
with tempfile.TemporaryDirectory() as tmp:
    dest=Path(tmp)
    save({},dest)
    assert json.loads((dest/"srg.json").read_text())==json.loads(json.dumps(replay({})))
    with (dest/"stages.csv").open() as f:
        rows=list(csv.DictReader(f))
        assert len(rows)==194 and rows[0]["stage"]=="Input" and rows[-1]["flip"]=="off"
        assert rows[1]["memory_after_step"]=="" and rows[4]["stage"]=="REFU"
    with (dest/"summary.csv").open() as f:
        rows=list(csv.DictReader(f))
        assert len(rows)==25
        close(float(rows[3]["plus_on"]),.521677973061234)
print("Parameter checks and exports passed.")
