"""Read-only links between the historical January grid, March records and the lab."""
from pathlib import Path
import hashlib, sys, io, zipfile
import numpy as np
import pandas as pd
from scipy.special import zeta

OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[2]
sys.path.insert(0,str(ROOT))
from kernel_torment import apply_phase_triad_sync, TriOctaPhaseLockModel, ModelParams
DL=Path(sys.argv[1]) if len(sys.argv)>1 else OUT/"originals"
inputs=pd.read_csv(OUT/'sources.csv').set_index('Name')
def read(name):
    raw=(DL/name).read_bytes()
    if hashlib.sha256(raw).hexdigest().upper()!=inputs.at[name,'SHA256']:
        raise ValueError("Source changed: "+name)
    return raw

for name in inputs.index: read(name)
zipdata=zipfile.ZipFile(io.BytesIO(read("simulations.zip")))
refs=pd.read_csv(OUT/"archive.csv").set_index("Name")
assert sorted(zipdata.namelist())==sorted(refs.index)
for name in refs.index:
    assert hashlib.sha256(zipdata.read(name)).hexdigest().upper()==refs.at[name,"SHA256"]
def table(name):
    return pd.read_csv(io.BytesIO(zipdata.read(name+".csv")),float_precision="round_trip")
# Reviewed numerical functions only. No Streamlit or self-test entry point.
ops={"__name__":"local_operator_extract"}
for name in ("refu.py","tgmo(1).py","probes.py"):
    exec(compile(read(name),name,"exec"),ops)

x=np.array([-2.,-.5,0.,.5,2.])
d={"input":x}
for mode in ["paper","signed"]:
    d[mode]=ops["rpco"](x,mode=mode)
print(pd.DataFrame(d))
pd.DataFrame(d).to_csv(OUT/'branches.csv',index=False)
assert d['paper'][2]==1 and d['signed'][2]==0

# On a periodic theta grid of size three, fields constant in phi implement L/a^2.
model=TriOctaPhaseLockModel(ModelParams())
assert np.array_equal(model.L,np.ones((3,3))-3*np.eye(3))
rng=np.random.default_rng(38)
resid=0
for v in np.vstack([np.eye(3),rng.normal(size=(50,3))]):
    grid=np.repeat(v[:,None],7,axis=1)
    lap=ops['toroidal_laplacian'](grid,a=1,b=.6)
    resid=max(resid,abs(lap-(model.L@v)[:,None]).max())
assert resid<1e-13
print("grid / triad maximum residual",resid)
sys.path.insert(0,str(OUT.parent/'TriOcta_Lab'))
import srg_replay as replay
assert np.allclose(replay.C,np.eye(3)+.618*model.L/3,rtol=0,atol=1e-15)
assert np.allclose(replay.R,np.exp(.577)*np.eye(3)+(np.exp(.577)-np.exp(-.423))*model.L/3,
                   rtol=0,atol=1e-15)
print("six-state C and R both checked against the triad matrix")

# Test the full default field one step and the sampled RMS/gain conventions.
H=ops["H"]
dt=.05
hmax=ops["compute_Hmax"](0.,100.)
lap=ops["make_tgmo_fn"](a=1.,b=.6)
a=np.random.RandomState(0).randn(128,128)
history=ops["run_refu"](a,steps=10,dt=dt,lam=.5,tgmo_fn=lap,D_fn=lambda v,t:v,
        nonlinear_fn=lambda v:.1*np.tanh(v),rpco_L=10,rpco_eps=1e-6,rpco_mode="paper",
        compute_global_Hmax=False,Hmax=hmax)
manual=ops["rpco"]((a+dt*lap(a)+.1*np.tanh(a))*(1+.5*H(0)/hmax),L=10,eps=1e-6)
np.testing.assert_allclose(history[1],manual,rtol=1e-14)
print("sampled and one-step RMS at 10",*(np.sqrt(np.mean((history[10]-history[k])**2)) for k in (0,9)))
print("gain into and from 10",*(1+.5*H(k*dt)/hmax for k in (9,10)))
flat,sat=ops['refu_step'](np.full((4,4),.5),0,.05,0,use_tgmo=False,use_H=False,detect_saturation=True)
assert sat and abs(np.log(flat)).max()<9
print("uniform .5 falsely indicates saturation",sat)
sizes=table('minimal_seed_conditions')
assert len(sizes)==48 and not sizes.emergence_rate.any()
bound=.1
for p in range(1,16):
    envelope=2*np.exp(-.5*p)+np.exp(-.3*p)+1.5*np.exp(-.7*p)+np.exp(-.4*p)
    bound=max(np.exp(-9),1.001*(1+.05*envelope/4.5)*bound+1e-9)
assert bound<.15
print("15-step upper bound from .1",bound)
print("N=20 rates",table('R_init_phase_sweep').iloc[11:15].values.tolist())
multi=table('multi_seed_interactions')
print(multi.loc[multi.scenario=='two_clusters','interaction_type'].value_counts().to_dict())

# The c=1 probe on heading angles. Rotations project out the first harmonic.
def third(theta):
    def component(phi):
        return sum(ops['fingerprint_probe'](theta+phi+2*np.pi*k/3,1.) for k in range(3))/(3*.37)
    return component(0.)+1j*component(-np.pi/6)
with np.load(OUT.parent/"TriOcta_Lab/data/probe.npz",allow_pickle=False) as f:
    archive=f["rows"]
rows=[]
for world,col in (("free",10),("gravity",28)):
    reference=pd.read_csv(OUT.parent/"037_Event_Gated_Export"/("triangle_"+world+".csv"))
    for event in reference.itertuples():
        v=archive[event.step,col:col+18].reshape(3,6)
        xy=v[:,3]+1j*v[:,4]
        assert np.min(np.abs(xy))>0
        theta=np.angle(xy)
        z=third(theta)
        direct=np.exp(3j*theta).mean()
        cl=np.argmax([z.real,z.imag,-z.real,-z.imag]) if abs(abs(z.real)-abs(z.imag))>1e-12 else -1
        assert cl==event.readout and abs(abs(z)-event.magnitude)<1e-12
        rows.append([world,event.step,z.real,z.imag,cl,abs(z-direct)])
d=pd.DataFrame(rows,columns=["receiver","step","Re_H3","Im_H3","class","absolute_error"])
assert len(d)==1141
d.to_csv(OUT/"compass.csv",index=False)
print("compass",len(d),d.absolute_error.max())
# Synthetic nonzero prestages. No assumption that receiver headings equal these phases.
err=0.
for _ in range(256):
    u=rng.normal(size=3)+1j*rng.normal(size=3)
    p=np.angle(u)
    z=third(p)
    delta=3*.02*(z*np.exp(-3j*p)).imag
    err=max(err,abs(apply_phase_triad_sync(u,.02)-u*np.exp(1j*delta)).max())
assert err<1e-13
print("kick residual",err)
phase_error=0.
for _ in range(128):
    u=rng.normal(size=(2,3))+1j*rng.normal(size=(2,3))
    stages=replay.stages(u,True)
    for row,sign in enumerate((-1,1)):
        before=third(np.angle(stages[2,row]))
        after=third(np.angle(stages[3,row]))
        phase_error=max(phase_error,abs(after-before*np.exp(sign*6j*replay.BETA)))
assert phase_error<1e-13
print("six-state TGMO rotation residual",phase_error)

phi=(1+np.sqrt(5))/2
scale=np.pi*np.e*phi
m=table("master_equation_verification")
ok=m.dropna(subset=["gamma_predicted"])
assert (ok.tower_idx>=0).all() and (m.gamma_predicted.isna()==(m.tower_idx<0)).all()
assert np.allclose(ok.gamma_predicted,zeta(2.*ok.tower_idx+3)/scale,rtol=1e-14)
s=ok[ok.lock_time<200]
print("gamma",scale,zeta(3.)/scale,1/scale,len(m),len(ok),len(s),s.gamma_predicted.corr(s.lock_time))
print("relative errors n>=3, n=3 (%)",100*(ok.loc[ok.tower_idx>=3,'gamma_predicted'].mean()*scale-1),100*(zeta(9.)-1))
print("steps/octave, units of 1/12 octave per step",np.log(2)/np.log(phi),12*np.log2(phi))
for title in ("tower_height","tower_phase_diagram"):
    tab=table(title)
    print(title,len(tab),tab.n_bands.unique(),tab.survival_rate.min())
t=table("srg_infinity_asymptotic")
print("Infinity",len(t),t.iloc[-1][["pass","R_max","R_mean","R_std","dark_matter_ratio"]].to_dict(),t.iloc[-1].R_std**2)
hb=table('heartbeat_fingerprints')
print('heartbeat',hb.freq.value_counts().to_dict(),hb.freq.std()/hb.freq.mean(),hb.freq.std(ddof=0)/hb.freq.mean())
print('4 indexed drives',.244*phi**np.arange(-2,2),'nearest bins',np.round(350*.244*phi**np.arange(-2,2))/350)
print("breathing",table("self_coupled_breathing").R_mean.nunique())
print("All operator and archive checks passed.")
