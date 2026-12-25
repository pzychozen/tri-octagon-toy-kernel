"""Small offline runs of every non-interactive option, isolated from the run library."""
import json, sys, subprocess, tempfile, os
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from catalog import TOOLS, defaults
errors=[]
for key in sys.argv[1:] or TOOLS:
    if key.startswith("classic") or key=="torus": continue
    p=defaults(key)
    small=dict(n_inits=2,seed_hi=0,steps=150,n_steps=80,workers=1,n_points=2,n_random=2,
               seeds_per_point=1,duration=2.,n_corridors=12,rsb_steps=40)
    p.update({k:v for k,v in small.items() if k in p})
    if key=="alignment":p.update(g=[.6625],lam=[0.,.02])
    if key=="srg":p.update(steps=24)
    if key=="suite":p.update(dt=[.05,.025],gap_width_deg=[24],coherence_min=[.8])
    if key=="patch39":p.update(gap_width_deg=30.,spawn_external=True,seed_hi=1)
    if key=="unified":p.update(lf_enable=True,lf_warmup=[5,10],lf_stride=25)
    if key=="edge":p["iters"]=3
    if key=="emission":p["regen_enabled"]=True
    with tempfile.TemporaryDirectory(prefix="triocta_") as td:
        path=Path(td)
        if key=="persistence":
            live=path/"20261224-000000-abcdef"
            live.mkdir()
            (live/"config.json").write_text(json.dumps(dict(key="live",params=defaults("live")|dict(steps=100,rsb_steps=12))))
            subprocess.run([sys.executable,"-B",str(root/"worker.py")],cwd=live,check=True,timeout=120)
            (live/"status.txt").write_text("complete")
            path=path/"scan"
            path.mkdir()
        (path/"config.json").write_text(json.dumps(dict(key=key,params=p)))
        result=subprocess.run([sys.executable,"-B",str(root/"worker.py")],cwd=path,timeout=150,
                              capture_output=True,encoding="utf-8",errors="replace")
        if result.returncode:
            errors.append(key)
            print(key,"FAILED",result.stdout[-250:],result.stderr[-950:],flush=True)
        else:
            print(key,"OK",len(list(path.rglob("*.*"))),"files",flush=True)
print("Failed:", errors)
sys.exit(bool(errors))
