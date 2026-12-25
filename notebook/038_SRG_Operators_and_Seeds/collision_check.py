"""Paper 038. Reproduce March collision summaries and test interventions on copies.
Run with 'python -B collision_check.py' in the torment environment. No kernel imports.
"""
from pathlib import Path
from copy import deepcopy
import hashlib
import numpy as np
import pandas as pd
from scipy.spatial.distance import pdist, squareform

OUT = Path(__file__).resolve().parent
SRC = OUT.parents[2]/"trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429"
original = (SRC/"srg_breathing_collision.py").read_bytes()
if hashlib.sha256(original).hexdigest() != "23c45b6ddc86fb4d1c2f47a2f42a8ec32561bb977bf986d15813acd059ad9078":
    raise ValueError("March collision excerpt changed")
# Only reviewed constants, H, RPCO, BreathingField, merge and FFT. No driver or IO.
env = dict(np=np, pdist=pdist, squareform=squareform)
exec(compile("\n".join(original.decode().splitlines()[38:222]),"March collision L39-222","exec"),env)
Field,merge,fft = (env[k] for k in ("BreathingField","merge_fields","measure_breathing_phase"))
source_rpc = env["rpco"]
counts = dict(calls=0,values=0,changed=0,clipped9=0,lo=np.inf,hi=0.)
def audit(x,L=9.,eps=1e-9):
    result = source_rpc(x,L,eps)
    fixed = source_rpc(x,9.,eps)
    z = np.log(abs(x)+eps)
    counts["calls"] += 1
    counts["values"] += x.size
    counts["changed"] += np.count_nonzero(fixed != result)
    counts["clipped9"] += np.count_nonzero(abs(z)>9)
    counts["lo"] = min(counts["lo"],abs(x).min())
    counts["hi"] = max(counts["hi"],abs(x).max())
    return result
env["rpco"] = audit

# Local comparison branch only. Keep t unchanged in H and the noise schedule.
excerpt = "\n".join(original.decode().splitlines()[38:222])
drive = "0.01 * np.sin(self.natural_freq[i] * 2*PI * t)"
assert excerpt.count(drive)==1
intervention = dict(np=np,pdist=pdist,squareform=squareform)
exec(compile(excerpt.replace(drive,"amplitude * np.sin(self.natural_freq[i] * 2*PI * (t - shift))"),
             "Local sine control","exec"),intervention)
intervention["rpco"]=audit
def control(field, *, shift=0, amplitude=.01):
    intervention.update(shift=shift,amplitude=amplitude)
    obj=deepcopy(field)
    obj.__class__=intervention["BreathingField"]
    return obj

def series(f,steps,parts):
    # One fresh post-merge source pass per row. L reads the incoming resonance.
    rows=[]
    for i in range(steps):
        f.evolve_pass()
        rows.append([f.rpco_L,*abs(f.resonance).reshape(parts,-1).mean(1)])
    return np.array(rows)

def check_equal(a,b):
    for name in ("positions","velocities","resonance","natural_freq","band_id"):
        np.testing.assert_array_equal(getattr(a,name),getattr(b,name))
    assert a.pass_count==b.pass_count

def compare_passes(f,g,n):
    # Two paths get identical random draws on every pass. Check all state arrays.
    assert f.breathing_epsilon==1 and g.breathing_epsilon==0
    obs=[]
    for _ in range(n):
        rng = np.random.get_state()
        f.evolve_pass()
        np.random.set_state(rng)
        g.evolve_pass()
        check_equal(f,g)
        assert g.rpco_L==9
        obs.append([f.rpco_L,*abs(f.resonance).reshape(2,-1).mean(1)])
    return np.array(obs)

def original_pair(seed,offset,durations):
    field = Field(50,seed=seed,spatial_offset=offset)
    fixed = deepcopy(field)
    fixed.breathing_epsilon=0.
    states={}
    for d in sorted(set(durations)):
        compare_passes(field,fixed,d-field.pass_count)
        states[d]=(deepcopy(field),deepcopy(fixed),np.random.get_state())
    return states

def corr(x,y):
    return float(np.corrcoef(x,y)[0,1])

contacts=[]
source_graph=Field._adjacency
def observed_graph(self):
    adj,dist=source_graph(self)
    if hasattr(self,'watch'):
        study,extra,parts=self.watch
        origin=np.repeat(np.arange(parts),self.N//parts)
        across=origin[:,None]!=origin[None,:]
        contacts.append(dict(study=study,extra=extra,step=self.pass_count,
            cross_edges=int(adj[across].sum()),edges=int(adj.sum()),
            closest_cross_distance=float(dist[across].min())))
    return adj,dist
Field._adjacency=observed_graph

def merger_metrics(trace):
    r=trace[:,1:].mean(1)
    return r[-30:].mean(),r[:50].std()/(r[100:].std()+1e-10)

def test_timing(A,B):
    saved=pd.read_csv(SRC/"phase_locked_merger.csv")
    records=[]
    for row in saved.itertuples():
        a,af,_=A[200+row.extra_a]
        b,bf,rng=B[200]
        np.random.set_state(rng)
        f=merge(a,b)
        np.random.set_state(rng)
        g=merge(af,bf)
        check_equal(f,g)
        start=np.random.get_state()
        clock=deepcopy(f)
        clock.pass_count=200
        phase=control(f,shift=row.extra_a)
        # A separate intervention on the inherited scalar only.
        edit=deepcopy(f)
        edit.rpco_L=123.
        edit.evolve_pass()
        np.random.set_state(start)
        probe=deepcopy(f)
        probe.evolve_pass()
        check_equal(probe,edit)
        assert edit.rpco_L==probe.rpco_L
        np.random.set_state(start)
        pre=abs(f.resonance).mean()
        f.watch=("timing",row.extra_a,2)
        trace=compare_passes(f,g,150)
        val,ratio=merger_metrics(trace)
        np.random.set_state(start)
        alt,_=merger_metrics(series(clock,150,2))
        np.random.set_state(start)
        sine,_=merger_metrics(series(phase,150,2))
        if row.extra_a==0:
            check_equal(f,phase)
        records.append(dict(extra_A=row.extra_a,L_A=a.rpco_L,L_B=b.rpco_L,delta_L=a.rpco_L-b.rpco_L,
            incoming_mean=pre,reference=row.R_final,replay=val,ratio=ratio,
            fixed_L9_last_pass=abs(g.resonance).mean(),last_pass=abs(f.resonance).mean(),
            clock_200=alt,sine_clock_200=sine,edited_L_same_first_state=True))
    df=pd.DataFrame(records)
    df.to_csv(OUT/"merger.csv",index=False)
    for k,l in (("delta_L","L_diff"),("incoming_mean","R_at_merge"),("replay","R_final"),("ratio","stabilization_ratio")):
        print(k,"max error",abs(df[k]-saved[l]).max())
    assert np.max(abs(df.reference-df.replay))<1e-10
    for v in ["reference","replay","clock_200","sine_clock_200","incoming_mean"]:
        print("r(delta_L,",v,")",corr(df.delta_L,df[v]))
    print("r(abs(delta_L),ratio)",corr(abs(df.delta_L),df.ratio))

def test_separate(A,B):
    rows=[]
    for row in pd.read_csv(SRC/"breathing_phase_collision.csv").itertuples():
        a=deepcopy(A[200][0])
        b,_,rng=B[200+row.offset]
        b=deepcopy(b)
        np.random.set_state(rng)
        joined=merge(a,b)
        a.pass_count=b.pass_count=joined.pass_count
        start=np.random.get_state()
        no_a,no_b=control(a,amplitude=0.),control(b,amplitude=0.)
        no_join=control(joined,amplitude=0.)
        joined.watch=("phase",row.offset,2)
        j=series(joined,200,2)
        np.random.set_state(start)
        j0=series(no_join,200,2)
        # Independent graphs, separate band centers and L values. Identical clock.
        # A and B draw normals in order, matching the two blocks of joined noise.
        np.random.set_state(start)
        separate=[]
        for _ in range(200):
            a.evolve_pass()
            b.evolve_pass()
            separate.append([abs(a.resonance).mean(),abs(b.resonance).mean()])
        s=np.array(separate)
        np.random.set_state(start)
        sep0=[]
        for _ in range(200):
            no_a.evolve_pass()
            no_b.evolve_pass()
            sep0.append([abs(no_a.resonance).mean(),abs(no_b.resonance).mean()])
        s0=np.array(sep0)
        assert abs(corr(*j[100:,1:].T)-row.R_correlation)<1e-10
        if row.offset==0:
            pd.DataFrame(dict(pass_after_join=np.arange(1,201),L_in=j[:,0],merged_A=j[:,1],
                merged_B=j[:,2],separate_A=s[:,0],separate_B=s[:,1],no_drive_A=s0[:,0],
                no_drive_B=s0[:,1])).to_csv(OUT/"pair_trace.csv",index=False)
        rows.append(dict(extra_B=row.offset,archive=row.R_correlation,merged=corr(*j[100:,1:].T),
             separate=corr(*s[100:].T),merged_mean_gap=abs(np.diff(j[-30:,1:].mean(0))[0]),
             separate_mean_gap=abs(np.diff(s[-30:].mean(0))[0]),
             merged_no_sine=corr(*j0[100:,1:].T),separate_no_sine=corr(*s0[100:].T),
             separate_rms_A=s[100:,0].std(),separate_rms_B=s[100:,1].std(),
             no_sine_rms_A=s0[100:,0].std(),no_sine_rms_B=s0[100:,1].std()))
    df=pd.DataFrame(rows)
    df.to_csv(OUT/"separate.csv",index=False)
    print(df.to_string(index=False))

def triple():
    fields=[]
    for i,(duration,offset) in enumerate(zip([200,250,300],[(-10,-5),(-2,3),(5,10)])):
        f=Field(40,seed=42+i*31,spatial_offset=offset)
        f.evolve(duration)
        fields.append(f)
    # Same two constructors and RNG draws as source lines 689-701.
    f=merge(merge(fields[0],fields[1]),fields[2])
    f.rpco_L=9.
    before=abs(f.resonance).reshape(3,40).mean(1)
    f.watch=("triple",0,3)
    trace=series(f,300,3)
    after=trace[-30:,1:].mean(0)
    print("triple",before,after,"CV",after.std()/(after.mean()+1e-10))
    print("triple late correlation",np.corrcoef(trace[100:,1:].T))
    pd.DataFrame(dict(group=list("ABC"),at_merge=before,last30=after)).to_csv(OUT/"group_means.csv",index=False)
    pd.DataFrame(trace,columns=["L_in","A","B","C"]).to_csv(OUT/"triple.csv",index_label="index_from_zero")

if __name__=="__main__":
    A=original_pair(42,(-8,-3),range(200,250,5))
    B=original_pair(137,(3,8),range(200,326,25))
    test_timing(A,B)
    test_separate(A,B)
    triple()
    contact=pd.DataFrame(contacts)
    assert len(contact)==3000
    contact.to_csv(OUT/"contacts.csv",index=False)
    print(contact.groupby('study').agg({'cross_edges':'sum','edges':'sum','closest_cross_distance':'min'}))
    print("Observed RPCO evaluations across all branches, copies and controls",counts)
    pd.DataFrame([counts]).to_csv(OUT/"clip_checks.csv",index=False)
    assert counts["changed"]==0
