"""Typed experiment definitions shared by the local form and the worker.
The browser cannot supply paths, commands or arbitrary script arguments.
"""
import math
import re

MODES = ("theta_scaled","theta_soft","simple")
Z = ("Z_total","Z_macro","Z_chiral")
TRI = dict(seed=24,g=.6625,eps=.003,lambda_phase=0.,steps=5000,dt=.02)
GATE = dict(gap_width_deg=5.,gap_center0=0.,gap_center1=7.,gap_center2=-7.,
            require_coherence=False,coherence_min=.65,n_sectors=24,
            emission_mode=("partial","coherent"),slip_tol=.25)
MODEL = dict(initial=("alignment","ui","raw"),k_mode=MODES,k_alpha=1.,k3_scale=1.,
             lambda_vp=.618,gamma=.577,theta_lock=.244,z_alpha=1.,z_beta=.5,
             phi_step_per_iter=1,d24_steps=12,omega_noise_sigma=0.,noise_sigma=0.,
             z_key=Z,w_kappa=0.)
RSB = dict(rsb=True,rsb_link=True,alpha=.6,rsb_seed=0,rsb_steps=300,kappa_L=.02,
           kappa_S=.3,mu=.6,rsb_gamma=.2,eta=.005,adaptive_alpha=False)
LIVE = TRI | MODEL | GATE | RSB
GRID = dict(seeds=[24],g=[.66,.6625,.665,.6675],eps=[.003],steps=5000,dt=.02)
BASIC = dict(seed=24,steps=1000,dt=.02,g=.6625,eps=.003,k3_scale=1.)
SEEDS = dict(seed_lo=0,seed_hi=3,eps=.05,g=.20,dt=.05)
PATCH = SEEDS | dict(steps=2000,k_mode=("theta_soft","theta_scaled","simple"),
                    k_alpha=1.,lambda_phase=[0.,.02],log_stride=10,jeff_zero=1e-6) | GATE | dict(
                    spawn_external=False,seed_speed=1.,seed_drag=.02,seed_trail_len=200)
LF = dict(lf_enable=False,lf_stride=50,lf_delta=1e-4,lf_K=5,lf_N=24,lf_eps_corridor=.05,
          lf_eta=1e-8,lf_s_thresh=.2,lf_warmup=[200],lf_alpha=.1,lf_persist=2)
TOOLS={}
def add(key,title,about,fields,script=None):
    TOOLS[key]=dict(title=title,about=about,fields=fields,script=script)

add("live","Shared state","One trajectory, two aligned shells.",LIVE)
add("water","Water domains","Replay both signs of the sixfold term using identical random draws. Inspect a domain in Water & Z. Each run saves both angle histories, neutral points and a summary.",
    dict(preset=("Low noise","High noise","Biased"),seed=24))
add("srg","SRG control pair","Compare the November 2025 six-state transfer with and without the helicity flip. Save both histories and all intermediate amplitudes. The memory probe averages core occupancy after each step and has no feedback.",
    dict(launch=("Corridor 0","Corridor 1","Corridor 2","Balanced","Phase -120","Phase +120"),
         sector=("Positive","Negative"), steps=24, half_life=3.))
add("persistence","Structural persistence","Scan a saved trajectory at horizontal detector offsets x, with y = 0. Compare the sign of the chiral projection with A − B at 550 nm and in broadband CIE Y. Weak reference samples are counted separately. No model steps are run.",
    dict(source="latest",offsets=[0.,.5,.75,1.,1.25,1.5,2.],stride=1,threshold=1e-6))
add("alignment","Geometric dominance","Replay the eight seed 24 cases or build a grid of g, ε, λ and seeds. Exports one figure and one array file per run.",
    GRID | dict(lam=[0.,.02],phi_step=1,z_alpha=1.,z_beta=.5))
add("explore","Parameter grid","Cross ε, g and k₃ with each seed. Includes the original run classification and stability flags.",
    GRID | dict(k3=[1.],n_corridors=12),"explore_sweep")
add("random","Random sweep","Sample the three positive ranges using the original logarithmic sampler.",
    dict(seeds=[24],n_random=8,rand_seed=12345,eps_range=[.001,.05],g_range=[.2,.67],k3_range=[.1,1.],steps=500,dt=.03,n_corridors=12),"explore_sweep")
add("wide","Wide scan","Sample the v4.0 parameter space across multiple processes. Each point runs all requested seeds.",
    dict(n_points=8,seeds_per_point=2,seed0=42,n_steps=500,dt=.05,workers=2,chunk=64,chunksize=1),"wide_scan_triocta")
add("edge","Boundary bisection","Bracket the first failing coupling. Keep unbracketed cases in the table.",
    dict(seeds=[24],eps=[.003],k3=[1.],dt=.02,steps=2000,g_lo=.64,g_hi=.72,tol=.0005,iters=20,
         fail=("boundary + nan_boundary","nan_boundary","boundary"),z_key=Z),"edge_map")
add("plasticity","Plasticity window","Measure threshold crossings, late plateaus and survival. Use an ε ladder to study duration.",
    GRID | dict(k3=[1.],z_key=Z,include_dkappa=False,thr=[.8,.9],late_frac=.5),"plasticity_map")
add("chirality","Chirality map","Track final signs, flips and mean absolute J across coupling, ε and λ VP. Uses the historical soft triplet.",
    dict(g=[.1,.2,.3],eps=[.02,.08],lambda_vp=[.4,.618,.9],seed_lo=0,seed_hi=3,steps=500,dt=.05))
add("theta","Theta ladder","Scan the soft triplet scale and read final κ, stage and identity.",dict(alpha=[.25,.5,1.,1.5],steps=200,dt=.05))
add("emission","Emission & regeneration","Run the channel gates with optional reattachment and phase filters.",
    SEEDS | dict(n_steps=2000,gap_width_deg=5.,gap_center0=0.,gap_center1=7.,gap_center2=-7.,
                 require_coherence=False,S_thresh=.999,regen_enabled=False,regen_require_coherence=False,
                 regen_S_thresh=.999,regen_phi_whitelist=[]),"run_seed_emission_csv")
add("patch39","Phase triad & lane probes","Sweep λ with per-channel gates and optional external trajectories. Includes class and six-ray tables when spawning is enabled.",PATCH,"run_patch39_unified")
add("unified","Unified diagnostics","Run event and slip logs with optional external trajectories and latent foreclosure. Enter several warmups for a sweep.",PATCH | LF,"run_unified_diagnostics")
add("suite","Fixed-duration suite","Cross time steps, gap widths and coherence gates. Select seeds 0–99 and duration 1000 to reproduce the 3,600-run grid.",
    dict(seed_lo=0,seed_hi=0,duration=10.,dt=[.1,.05,.025],g=.2,eps=.05,lambda_phase=.05,
         gap_width_deg=[24,30,36],coherence_min=[.8,1.,1.2],include_off=True,log_stride=1))
add("sims_ensemble","SIMS ensemble","Sweep g and ε across paired seeds. Save velocity windows, first exits and coherence for the SIMS workspace. Uses UI initialization, theta_scaled and an explicit k₃ multiplier. The reference uses effective scale 1.",
    dict(eps=[.0002],g=[.6668,.667,.6672],seed_lo=0,seed_hi=5,steps=2000,dt=.02776,k3_scale=1.,lambda_phase=.001))
add("sims","Survival & event grid","Run the minimal SIMS experiment with phase distance to six rays.",GRID | dict(gap_deg=24.,require_coh=False,coh_min=.8),"run_sims_minimal")
add("ic","Initial conditions","Run the historical ensemble robustness diagnostic.",dict(seed=123,n_inits=32,g=.2,eps=.05))
add("corridors","Corridor spectroscopy","Count strong changes over initial conditions and CP windows.",dict(seed=321,n_inits=32,g=.2,eps=.05,frac_of_max=.5))
add("long","Long-time stability","Compare the early and late portions of a run.",dict(seed=999,steps=2000,g=.2,eps=.05,dt=.05,frac_of_max=.5))
add("noise","Measurement noise","Test the agreement of strong-step masks under observer noise.",dict(seed=1234,g=.2,eps=.05,steps=200,dt=.05,noise_sigma_k=.01,noise_sigma_z=.01,noise_sigma_J=.01,frac_of_max=.5))
add("spike","Z spike diagnostic","Locate spikes in the selected Z series and inspect a local window.",dict(seed=24,eps=.003,g=.665,k3=1.,dt=.02,steps=1000,z_key=Z,include_dkappa=False,spike_mode=("pctl","abs"),spike_value=.99,window=25,last_n_3d=500),"z_spike_diagnostic")
add("side","Chiral side probe","Inspect a single Z projection and its relationship to J.",BASIC | dict(zkey=("Z_chiral","Z_total","Z_macro")),"side_zchiral_probe")
add("sanity","Sanity report","Inspect finite fractions, chirality commitment and corridor statistics.",BASIC | dict(n_corridors=12),"sanity_report")
add("rsb_phase","RSB phase diagram","Sweep spectral contraction α and seed using v4.0 classification.",
    dict(alpha=[0.,.1,.2,.3,.4,.5,.6,.7,.8,.9],seeds=[0,1,2],steps=300))
add("rsb_grid","RSB parameter grid","Cross all five RSB parameter lists for each seed.",dict(seeds=[0],steps=250,kappa_L=[.02],mu=[.6],gamma=[.2],eta=[.005],alpha=[0.,.3,.6,.9]))
add("golden","Golden regression","Replay the original 12 reference cases, including expected failures, with the TORMENT step.",{})
for key,label,script in [
    ("fig_standard","Standard simulation","run_sim"),("fig_chiral","Chirality lab","chirality_lab"),
    ("fig_eigen","Laplacian & linearization","eigen_analysis"),("fig_entropy","RSB entropy","rsb_entropy_demo"),
    ("fig_bands","RSB band trajectories","rsb_dom_band_demo"),("fig_waterfall","RSB waterfall","rsb_spectral_demo")]:
    add(key,label,f"Run {script}.py with its original preset. View the figures and console report in the run library.",{},script)
for key,label,script in [
    ("classic","TriOcta + RSB","toy_ui"),("torus","3D torus","toy_3d_triocta"),
    ("classic_live","Live controls","toy_ui_live"),("classic_lab","Original toy lab","toy_lab")]:
    add(key,label,"Open the v4.0 Matplotlib application in its own window. Close that window to end the run.",{},script)

def defaults(key):
    return {k:(v[0] if isinstance(v,tuple) else v) for k,v in TOOLS[key]["fields"].items()}

def catalog():
    return {k:dict(title=s["title"],about=s["about"],defaults=defaults(k),
                   choices={n:v for n,v in s["fields"].items() if isinstance(v,tuple)})
            for k,s in TOOLS.items()}

def validate(key, raw):
    if not isinstance(key,str) or key not in TOOLS or not isinstance(raw,dict):
        raise ValueError("Unknown experiment")
    spec=TOOLS[key]["fields"]
    if set(raw)-set(spec):
        raise ValueError("Unknown parameter")
    def convert(name,v,d):
        if name=="source":
            if not isinstance(v,str) or not re.fullmatch(r"latest|\d{8}-\d{6}-[0-9a-f]{6}",v):
                raise ValueError("Choose a completed shared state.")
            return v
        if isinstance(d,tuple):
            if v not in d: raise ValueError(name)
            return v
        if isinstance(d,list):
            if isinstance(v,str):
                v=re.split(r"[,\s]+",v.strip()) if v.strip() else []
            if not isinstance(v,list) or (d and not v) or len(v)>100000:
                raise ValueError(f"Check the list for {name}")
            if name.endswith("_range") and len(v)!=2: raise ValueError("Enter two range endpoints")
            return [convert(name,x,d[0] if d else 0) for x in v]
        if isinstance(d,bool):
            if not isinstance(v,bool): raise ValueError(name)
            return v
        try:
            x=float(v)
            if not math.isfinite(x) or (type(d)==int and not x.is_integer()): raise ValueError
            if type(d)==int: x=int(x)
        except (ValueError,TypeError,OverflowError):
            raise ValueError(f"Enter a valid number for {name}") from None
        if (name in {"dt","steps","n_steps","rsb_steps","n_points","seeds_per_point","n_inits","iters","tol",
                     "d24_steps","n_sectors","n_corridors","chunk","chunksize","log_stride","lf_stride","lf_K","lf_N",
                     "seed_trail_len","n_random","duration","window"} or name.endswith("_range")) and x<=0:
            raise ValueError(f"{name} must be positive")
        if (name.startswith(("seed","noise_sigma")) or name in ("rsb_seed","rand_seed","omega_noise_sigma","workers","gap_width_deg","lf_warmup")) and x<0:
            raise ValueError(f"{name} cannot be negative")
        return x
    p={k:convert(k,v,spec[k]) for k,v in (defaults(key)|raw).items()}
    if key=="sims_ensemble":
        n=len(p["eps"])*len(p["g"])*(p["seed_hi"]-p["seed_lo"]+1)
        if p["seed_hi"]>4294967295 or not 2<=p["steps"]<=50000:
            raise ValueError("Choose seeds up to 4294967295 and 2–50,000 samples.")
        if any(len(set(p[k]))!=len(p[k]) or len(p[k])>64 for k in ("eps","g")):
            raise ValueError("Enter up to 64 distinct values per axis.")
        if n>10000 or n*p["steps"]>20000000:
            raise ValueError("Split this sweep into groups of up to 10,000 histories and 20 million total samples.")
    if key=="water" and p["seed"]>4294967295:
        raise ValueError("Choose an integer seed from 0 to 4294967295.")
    if key=="srg":
        if not 3<=p["steps"]<=120: raise ValueError("Choose 3 to 120 SRG transfers.")
        if not .25<=p["half_life"]<=120: raise ValueError("Choose a memory half-life from 0.25 to 120 steps.")
    if key=="persistence":
        if not 1<=p["stride"]<=50000: raise ValueError("Choose a stride from 1 to 50,000.")
        if not 1e-12<=p["threshold"]<=1: raise ValueError("Choose a threshold from 1e−12 to 1.")
        if len(p["offsets"])>24 or any(abs(x)>2.6 for x in p["offsets"]):
            raise ValueError("Choose up to 24 offsets in the field from −2.6 to 2.6.")
    if p.get("seed_hi",0)<p.get("seed_lo",0): raise ValueError("Last seed must be at least the first seed")
    if key=="live" and not (2<=p["steps"]<=50000 and 10<=p["rsb_steps"]<=5000):
        raise ValueError("Playback supports 2–50,000 samples and 10–5,000 RSB steps. Use a scan for longer runs.")
    if key=="edge" and p["g_hi"]<=p["g_lo"]: raise ValueError("Upper coupling must exceed lower coupling")
    if key=="suite" and any(abs(p["duration"]/dt-round(p["duration"]/dt))>1e-7 or dt>p["duration"] for dt in p["dt"]):
        raise ValueError("Duration must be a positive multiple of each time step")
    return p
