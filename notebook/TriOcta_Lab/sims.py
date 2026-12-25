"""SIMS observers. The worker and the single-seed replay both call the lab's native recorder."""
import csv
import itertools
import json
from pathlib import Path

import numpy as np

from catalog import defaults
from experiment import trajectory
from definitions import compute_recursive_velocity_geom

REFERENCE = Path(__file__).resolve().parent / "data" / "sims"
BASE = dict(dt=.02776, steps=2000, k3_scale=1., lambda_phase=.001)
# The original scan passed the float 0.1 as the selector's mode, leaving k3 unscaled.
KEYS = ("eps", "g", "seed")


def recorded_cases():
    cases = {}
    for path in sorted(REFERENCE.glob("plasticity_*.csv")):
        with path.open(encoding="utf8") as f:
            for r in csv.DictReader(f):
                k = float(r["eps"]), float(r["g"]), int(r["seed"])
                if k in cases and cases[k] != r:
                    raise ValueError(f"Inconsistent overlapping row {k}")
                cases[k] = r
    if len(cases) != 7600:
        raise ValueError("Expected 7,600 distinct SIMS cases.")
    return [(dict(zip(KEYS,k)) | BASE, r) for k,r in sorted(cases.items())]


def first(mask):
    return int(np.argmax(mask)) if mask.any() else len(mask)


def parameters(p):
    return defaults("live") | {k:p[k] for k in (*KEYS,*BASE)} | dict(
        rsb=False, initial="ui", k_mode="theta_scaled", z_key="Z_total", w_kappa=0.)


def history(p):
    return trajectory(parameters(p))


def measures(h):
    o, z = h["Omega"], h["Z_total"]
    v, parts = compute_recursive_velocity_geom(h, z_key="Z_total", w_kappa=0., return_components=True)
    # Keep the archival radius arithmetic, including overflows of its squared terms.
    radius = np.sqrt(z[:,0]**2+z[:,1]**2+z[:,2]**2)
    good = np.isfinite(o).all(axis=1)
    valid = good & (o != 0).all(axis=1)
    S = abs(np.exp(3j*np.angle(o)).mean(axis=1))
    S[~valid] = np.nan
    fields = dict(omega_exit=first(~good), radius_exit=first(~np.isfinite(radius)),
                  phase_exit=first(~valid), radius_count=int(np.isfinite(radius).sum()))
    for label,threshold in (("08",.8),("09",.9)):
        hits = np.flatnonzero(np.isfinite(v) & (v>=threshold))
        fields["last"+label] = int(hits[-1]+1) if hits.size else 0
        fields["hits"+label] = int(hits.size)
    return fields, S, v, parts, radius


def summarize(case):
    p, old = case
    with np.errstate(all="ignore"):
        h = history(p)
        obs,S,v,_,_ = measures(h)
        finite = v[np.isfinite(v)]
        plateau = float(np.median(finite[len(finite)//2:])) if len(finite) else None
    if old:
        # Row-level verification precedes inclusion in the historical display.
        expected = [float(old["z_radius_finite_frac"])*p["steps"],float(old["vrec_plateau_median"])]
        actual = [obs["radius_count"],plateau]
        for suffix in ("08","09"):
            threshold = "0."+suffix[1]
            expected.extend([float(old["t_last_vrec_ge_"+threshold]),int(old["n_vrec_ge_"+threshold])])
            actual.extend([obs["last"+suffix]*p["dt"],obs["hits"+suffix]])
        if not np.allclose(actual,expected,rtol=1e-9,atol=1e-10,equal_nan=True):
            raise ValueError(f"Reference mismatch {p}: {actual} vs {expected}")
    return {k:p[k] for k in KEYS} | obs | dict(plateau=plateau), S


def write_dataset(dest, setup, cases, results, reference=False):
    path = dest/"coherence.npy"
    waves = np.lib.format.open_memmap(path, mode="w+", shape=(len(cases),setup["steps"]), dtype="<f8")
    rows = []
    for i,(row,S) in enumerate(results):
        waves[i] = S
        rows.append(row)
        if i%100==99 or i+1==len(cases):
            print(f"{i+1:,} / {len(cases):,} histories",flush=True)
    waves.flush()
    del waves
    if len(rows)!=len(cases):
        raise ValueError("Incomplete SIMS dataset")
    with (dest/"summary.csv").open("w",encoding="utf8",newline="") as stream:
        w = csv.DictWriter(stream,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
    data = dict(settings=setup, reference=reference, rows=rows)
    (dest/"sims.json").write_text(json.dumps(data,allow_nan=False,separators=(",",":")),encoding="utf8")
    print("Reference verified" if reference else "SIMS ensemble saved",flush=True)


def save(p, dest=Path(".")):
    setup = {k:p[k] for k in BASE}
    cases = [(dict(zip(KEYS,k)) | setup,None) for k in itertools.product(
        sorted(p["eps"]), sorted(p["g"]), range(p["seed_lo"],p["seed_hi"]+1))]
    write_dataset(dest,setup,cases,map(summarize,cases))


def confirmations(waves, limits, cut, dwell):
    """First *confirmation* of a low spell. Censor at the first undefined phase."""
    n,steps = waves.shape
    result = np.full(n,steps,dtype=int)
    if dwell > steps:
        return result
    # Use cumulative counts so memory and cost stay bounded even for long dwells.
    low = waves < cut
    if dwell>1:
        counts = low.cumsum(axis=1,dtype=np.int32)
        counts[:,dwell:] -= counts[:,:-dwell]
        low = counts == dwell
    ends = low.argmax(axis=1)
    found = low.any(axis=1) & (ends < limits)
    result[found] = ends[found]
    return result


def replay(p, row):
    """Use the exact same step recorder and the two existing optical probes."""
    from observations import fields
    from experiment import numeric
    with np.errstate(all="ignore"):
        h = history(p)
        obs,S,v,parts,radius = measures(h)
        if any(row[k]!=value for k,value in obs.items()):
            raise ValueError("Replay disagrees with the saved summary. Check the lab version.")
        o = h["Omega"]
        scale = np.max(abs(o),axis=1)
        scale[~np.isfinite(scale) | (scale==0)] = np.nan
        u = o/scale[:,None]
        u /= np.linalg.norm(u,axis=1,keepdims=True)
        power = abs(u)**2
        a = dict(S=S, radius=radius, v=np.r_[np.nan,v], dZ=np.r_[np.nan,parts["dZ"]],
                 dphi=np.r_[np.nan,parts["dphi"]], corridor=np.r_[np.nan,.5*parts["dcorr"]],
                 center=abs(u.sum(axis=1))**2/3)
        for i in range(3):
            a["I"+str(i+1)] = power[:,i]
        for lag in (1,2):
            tv = np.sum(abs(power[lag:]-power[:-lag]),axis=1)/2
            a["tv"+str(lag)] = np.r_[np.full(lag,np.nan),tv]
        for x,tag in ((1,"1"),(1.5,"15")):
            mono,xyz = fields(u,x)
            for prefix,pair in (("",mono),("Y",xyz[:,:,1])):
                A,B = pair.T
                for key,values in (("A",A),("B",B),("mean",(A+B)/2),("diff",A-B)):
                    a[prefix+key+tag] = values
        a["reflection_error"] = np.r_[np.nan,np.diff(a["mean15"])+(2/3)*np.diff(a["I1"])]
    # Keep both quadratures for the read-only matrix observer. Nulls mark invalid samples.
    return dict(params=parameters(p),series={k:numeric(x) for k,x in a.items()},
                phi_index=numeric(h["phi_index"]),
                omega=numeric(np.stack((o.real,o.imag),axis=2).reshape(len(o),6)))


def query(root, data):
    doc = json.loads((root/"sims.json").read_text(encoding="utf8"))
    rows,settings = doc["rows"],doc["settings"]
    if data.get("trace"):
        wanted = tuple(data[k] for k in KEYS)
        row = next((r for r in rows if tuple(r[k] for k in KEYS)==wanted),None)
        if row is None:
            raise ValueError("Seed unavailable in this sweep.")
        return replay(settings | row,row)
    epsilons = sorted({r["eps"] for r in rows})
    eps = data.get("eps",epsilons[0])
    cut,dwell = data.get("cut",.5),data.get("dwell",8)
    if not 0<=cut<=1 or type(dwell)!=int or not 1<=dwell<=50000:
        raise ValueError("Choose a coherence threshold from 0 to 1 and 1–50,000 consecutive samples.")
    focus = data.get("grid")=="focus"
    def belongs(r):
        if r["eps"]!=eps:
            return False
        if not doc["reference"]:
            return True
        if focus:
            return r["seed"]<200 and r["g"] in (.666,.6665,.667,.6675,.668)
        return .6668<=r["g"]<=.6675
    ids = [i for i,r in enumerate(rows) if belongs(r)]
    if not ids:
        raise ValueError("No such ε in this ensemble.")
    selected = [rows[i] for i in ids]
    waves = np.load(root/"coherence.npy",mmap_mode="r",allow_pickle=False)
    if waves.shape!=(len(rows),settings["steps"]):
        raise ValueError("Incomplete coherence history.")
    batch = max(1,500000//settings["steps"])
    for i in range(0,len(ids),batch):
        block = selected[i:i+batch]
        limits = np.array([r["phase_exit"] for r in block])
        hits = confirmations(waves[ids[i:i+batch]],limits,cut,dwell)
        for r,j in zip(block,hits):
            r["coherence_exit"] = int(j)
            r["joint_exit"] = min(int(j),r["omega_exit"],r["radius_exit"],r["phase_exit"])
    return dict(rows=selected,settings=settings,epsilons=epsilons,eps=eps,reference=doc["reference"],
                cut=cut,dwell=dwell)



if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor
    import argparse
    parser=argparse.ArgumentParser(description="Build the local SIMS reference from the three supplied tables.")
    parser.add_argument("--verify-archive",action="store_true",required=True)
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    cases=recorded_cases()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        write_dataset(REFERENCE,BASE,cases,pool.map(summarize,cases,chunksize=12),True)
