"""Runs inside one fresh run folder. No commands or script names come from the UI."""
import csv
import itertools
import json
import os
from pathlib import Path
import runpy
import shutil
import sys

from catalog import TOOLS, validate

ROOT = Path(__file__).resolve().parent
V40 = ROOT / "v40"
sys.path.insert(0, str(V40))


def invoke(script, params=None):
    sys.argv = [str(V40 / (script + ".py"))]
    for name, val in (params or {}).items():
        if val is False or val == "" or val == []:
            continue
        sys.argv.append("--" + name)
        if val is not True:
            sys.argv.extend(map(str, val if isinstance(val,list) else [val]))
    print("Running", script, *sys.argv[1:], flush=True)
    runpy.run_path(sys.argv[0], run_name="__main__")


def write(rows):
    with open("summary.csv","w",newline="",encoding="utf-8") as f:
        writer=None
        for row in rows:
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=list(row))
                writer.writeheader()
            writer.writerow(row)
            f.flush()


def summaries(paths):
    for path in paths:
        with path.open(encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                yield dict(source=path.parent.name,**row)


def alignment(p):
    import diagnose_bottom_lid
    paths=[]
    for i,(g,e,lam) in enumerate(itertools.product(p["g"],p["eps"],p["lam"])):
        out = Path(f"case_{i+1:03}")
        opts=p | dict(g=g,eps=e,lam=lam,out=str(out))
        sys.argv=["diagnose_bottom_lid.py"]
        for k,v in opts.items():
            sys.argv.extend(["--"+k,*map(str,v if isinstance(v,list) else [v])])
        print(f"{out}  g = {g}   ε = {e}   λ = {lam}")
        diagnose_bottom_lid.main()
        paths.append(out/"bottomlid_summary.csv")
    write(summaries(paths))


def patch(key,p):
    root=Path("outputs_patch39_unified" if key=="patch39" else "outputs_unified")
    paths=[]
    for lam,warm in itertools.product(p["lambda_phase"],p.get("lf_warmup",[None])):
        folder=root / (f"lambda_{lam}" + (f"_warmup_{warm}" if warm is not None else ""))
        if folder.exists():
            continue
        args=p | dict(outdir=str(folder),lambda_phase=lam)
        if warm is not None:
            args["lf_warmup"]=warm
        invoke(TOOLS[key]["script"],args)
        paths.append(folder/"summary.csv")
    write(summaries(paths))
    if key=="patch39" and p["spawn_external"]:
        for path in root.glob("*/seed_trajectories_seed*.csv"):
            with path.open() as f:
                next(f,None)
                if next(f,None):
                    invoke("analyze_seed_trajectories")
                    invoke("summarize_ray_alignment")
                    invoke("heatmap_ray_alignment")
                    break
        else:
            print("No external trajectories recorded.")


def suite(p):
    for dt, gap, coh in itertools.product(p["dt"],p["gap_width_deg"],
                                            ([None] if p["include_off"] else [])+p["coherence_min"]):
        steps=round(p["duration"]/dt)
        mode="OFF" if coh is None else f"ON_cmin_{coh}"
        folder="outputs_dt_optional_suite/"+f"dt_{dt}_steps_{steps}_gap_{gap}_coh_{mode}".replace(".","p")
        if Path(folder).exists():
            continue
        args={k:p[k] for k in ("seed_lo","seed_hi","g","eps","lambda_phase","log_stride")}
        args.update(dt=dt,steps=steps,gap_width_deg=gap,outdir=folder)
        if coh is not None:
            args.update(require_coherence=True,coherence_min=coh)
        invoke("run_unified_diagnostics",args)
    invoke("collect_optional_suite")
    out=Path("outputs_dt_optional_suite/_aggregated")
    if (out/"ray_event_alignment_all.csv").exists():
        invoke("plot_optional_suite")


def sweep(key,p):
    if key=="theta":
        from param_scan import run_for_alpha
        for a in p["alpha"]:
            k,s,i=run_for_alpha(a,p["steps"],p["dt"])
            yield dict(alpha=a,kappa=k,stage=s,identity=i)
    elif key=="rsb_phase":
        from rsb_phase_scan import scan_phase_diagram
        for a,s,l in scan_phase_diagram(p["alpha"],p["seeds"],p["steps"]):
            yield dict(alpha=a,seed=s,regime=l)
    elif key=="rsb_grid":
        from rsb_param_scan import param_sweep
        for seed in p["seeds"]:
            for row in param_sweep(p["kappa_L"],p["mu"],p["gamma"],p["eta"],p["alpha"],p["steps"],seed):
                yield dict(seed=seed,**row)
    elif key=="chirality":
        import numpy as np
        from chirality_param_scan import ModelParams,default_k_triplet,run_single,classify_run
        for g,eps,lam in itertools.product(p["g"],p["eps"],p["lambda_vp"]):
            params=ModelParams(g=g,eps=eps,lambda_vp=lam,k_vals=default_k_triplet("theta_soft"))
            signs,flips,mag=[],0,[]
            for seed in range(p["seed_lo"],p["seed_hi"]+1):
                j=run_single(params,seed,p["steps"],p["dt"])
                s,f=classify_run(j)
                signs.append(s)
                flips+=int(f)
                mag.append(abs(j[-1]))
            print(f"g={g} eps={eps} lambda_vp={lam} seeds={len(signs)}")
            yield dict(g=g,eps=eps,lambda_vp=lam,positive=signs.count(1),negative=signs.count(-1),
                       zero=signs.count(0),flips=flips,mean_absJ_final=np.mean(mag))


def diagnostic(key,p):
    import diagnostics as d
    import numpy as np
    from model_core import ModelParams
    args=p.copy()
    params=ModelParams(g=args.pop("g"),eps=args.pop("eps"))
    if "steps" in args:
        args["n_steps"]=args.pop("steps")
    fn={"ic":d.run_ic_scan,"corridors":d.run_corridor_spectroscopy_scan,
        "long":d.run_long_time_stability_test,"noise":d.run_noise_robustness_test}[key]
    result=fn(params,**args)
    Path("diagnostics.json").write_text(json.dumps(result,indent=2,default=lambda v:np.asarray(v).tolist()))


def figures(script):
    """Capture the same figures that the desktop script sends to plt.show()."""
    from matplotlib import pyplot as plt
    from unittest.mock import patch as replace
    count=0
    def capture(*args,**kwargs):
        nonlocal count
        for number in plt.get_fignums():
            count+=1
            fig=plt.figure(number)
            fig.savefig(f"{script}_{count:02}.png",dpi=135,bbox_inches="tight")
            plt.close(fig)
    with replace.object(plt,"show",capture):
        invoke(script)
        capture()
    if not count:
        raise RuntimeError("The script returned no figures")


def execute(key,p):
    if not key.startswith("classic") and key!="torus":
        os.environ["MPLBACKEND"]="Agg"
    else:
        os.environ["MPLBACKEND"]="TkAgg"
    if key=="live":
        from experiment import run
        run(p)
    elif key=="srg":
        from srg_replay import save
        save(p)
    elif key=="sims_ensemble":
        from sims import save
        save(p)
    elif key=="water":
        from water import save
        save(p)
    elif key=="persistence":
        from observations import persistence
        persistence(p, Path.cwd().parent)
    elif key.startswith("fig_"):
        figures(TOOLS[key]["script"])
    elif key=="alignment":
        alignment(p)
    elif key=="suite":
        suite(p)
    elif key in ("patch39","unified"):
        patch(key,p)
    elif key in ("theta","chirality","rsb_phase","rsb_grid"):
        write(sweep(key,p))
    elif key in ("ic","corridors","noise","long"):
        diagnostic(key,p)
    elif key=="golden":
        shutil.copytree(V40/"golden","golden")
        invoke("run_tests")
    else:
        args=p.copy()
        if key in ("explore","random","wide","edge","plasticity"):
            args["out"]="summary.csv"
        if key=="edge":
            args["fail"]=args["fail"].split(" + ")
        if key=="emission":
            args["regen_phi_whitelist"]=",".join(map(str,args["regen_phi_whitelist"]))
        invoke(TOOLS[key]["script"],args)
    print("Finished",TOOLS[key]["title"],flush=True)


if __name__=="__main__":
    request=json.loads(Path("config.json").read_text(encoding="utf-8"))
    execute(request["key"], validate(request["key"],request["params"]))
