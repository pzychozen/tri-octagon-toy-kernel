"""042 carrier isolation. Run from 042_Portal_Geometry with python -B carrier_study/experiment.py."""
import csv
from copy import deepcopy
from itertools import product
import hashlib
import sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
assert hashlib.sha256((ROOT/"originals"/"portal_geometry.py").read_bytes()).hexdigest() == "5e0048e843819f4972a71dbc8acfc4e491b3708698c0315ff671156f0b9598e3"
from timing_reset import DONORS, RECEIVERS, make_pair, free, write_states, ANGLE, FLOOR

LENGTH=257
N,S,C,D=1,2,4,8    # scale, radial shape, common angle (channel 0), relative phases
LABELS=["twin","norm","shape","amplitudes","common_phase","N+C","S+C","N+S+C",
        "relative_phases","N+D","relative_geometry","N+S+D","phases","N+C+D","normalized","full"]
FIELDS=["memory","J","h","norm","log_ratio","J_normalized"]
def save(name,rows):
    with (HERE/(name+".csv")).open("w",encoding="utf-8",newline="") as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)

def factors(z):
    r=np.abs(z)
    assert np.min(r)>0
    n=np.linalg.norm(z)
    u=z/r
    return n,r/n,u[0],u*np.conj(u[0])

def combine(a,b,mask):
    if mask==0: return b.copy()
    if mask==15: return a.copy()
    live,base=factors(a),factors(b)
    n,s,c,d=[(live if mask&(1<<i) else base)[i] for i in range(4)]
    # One radial and one angular factorization. Avoid extra rounding for an intact phase vector.
    if mask&(C|D) in (0,C|D):
        z=a if mask&C else b
        u=z/np.abs(z)
    else:
        u=c*d
    if mask&(N|S) in (0,N|S):
        r=np.abs(a if mask&N else b)
    else:
        r=n*s
    return r*u

def contrast(z):
    return np.log(abs(z[2])/abs(z[0]))

def at_cut(z,twin,before):
    n,s,c,d=factors(z)
    n0,s0,c0,d0=factors(twin)
    return dict(norm=n-n0,shape_distance=np.linalg.norm(s-s0),common_phase=np.angle(c*c0.conjugate()),
                relative_phase=np.max(abs(np.angle(d*d0.conj()))),angle_distance=np.max(abs(np.angle(z*twin.conj()))),
                log_ratio=contrast(z)-contrast(twin),ratio_vs_pre=contrast(z)-contrast(before),
                ratio_twin_drift=contrast(twin)-contrast(before),
                normalized_product=np.prod(s)-np.prod(s0),
                **{f"shape_{i}":s[i]-s0[i] for i in range(3)},
                **{f"share_{i}":s[i]**2-s0[i]**2 for i in range(3)})

def sample(s):
    return [s.z_mem,s.jeff,s.shell_h,s.kappa,contrast(s.Omega),s.jeff_norm]

def trajectory(q,base,z):
    # Substituting the twin scalar state also excludes shell, velocity and stale z as information sources.
    s=deepcopy(base)
    s.Omega=z.copy()
    result=np.empty((LENGTH,len(FIELDS)))
    result[0]=sample(s)
    for t in range(1,LENGTH):
        free(q,s)
        result[t]=sample(s)
    return result

def run():
    cuts,params=[],[]
    delta=np.empty((96,16,LENGTH,len(FIELDS)))
    original=np.empty((96,3,3),dtype=complex)
    control=np.empty((96,2,LENGTH))
    for i,j in product(range(len(DONORS)),range(len(RECEIVERS))):
        q=make_pair(DONORS[i],RECEIVERS[j])
        for delay in range(4):
            b=write_states(q,0)[64]
            y=b.Omega
            base=trajectory(q,b,y)
            unit_ref=trajectory(q,b,y/np.linalg.norm(y))
            for bit in (-1,1):
                x=write_states(q,bit)[64].Omega
                k=len(cuts)
                params.append([i,j,delay,bit])
                before=q.state_B.Omega
                original[k]=[x,y,before]
                cuts.append(dict(trial=k,donor=i,receiver=j,delay=delay,bit=bit,
                                 **at_cut(x,y,before)))
                delta[k,0]=0.
                for mask in range(1,16):
                    z=combine(x,y,mask)
                    for s,a,c,f in zip(factors(z),factors(x),factors(y),(N,S,C,D)):
                        assert np.max(np.abs(s-(a if mask&f else c)))<3.e-15
                    delta[k,mask]=trajectory(q,b,z)-base
                # Independent control with the same unit norm on both sides at the cut.
                z=combine(x,y,S)
                control[k,0]=(trajectory(q,b,z/np.linalg.norm(z))-unit_ref)[:,0]
                # A scale difference removed from a pure scale transplant must not yield a new message.
                sham=combine(combine(x,y,N),y,S)
                control[k,1]=(trajectory(q,b,sham)-base)[:,0]
            q.step()
        print("Completed",len(cuts),"cases",flush=True)
    assert len(cuts)==96 and np.isfinite(delta).all() and not delta[:,:,0,0].any()
    params=np.array(params)
    # Compare the full oscillator transplant to the independent 042 one-reset record with the original shell.
    prior=np.empty((96,LENGTH))
    with (ROOT/"regeneration_trials.csv").open() as f:
        key={tuple(a):i for i,a in enumerate(params)}
        for r in csv.DictReader(f):
            k=key[tuple(int(r[a]) for a in ("donor","receiver","delay","bit"))]
            prior[k,int(r["lag"])]=float(r["once_mem"])
    assert np.array_equal(prior,delta[:,15,:,0])
    print("Full trace reproduced, including original shell control. Sham max",abs(control[:,1]).max())
    save("cut",cuts)
    np.savez_compressed(HERE/"traces.npz",delta=delta,fields=np.array(FIELDS),masks=np.array(LABELS),
                        params=params,original=original,controls=control)

if __name__=="__main__":
    run()
