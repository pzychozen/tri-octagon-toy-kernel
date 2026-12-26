"""Check all eight-by-eight late transitions and history-dependent reversal."""
from copy import deepcopy
import sys
from multiprocessing import Pool
import numpy as np
from bearing import axes, radius, bits, directions, read
from native import folder, p, params, ModelState, TriOctaPhaseLockModel

assert not any(params.delta_vals) and params.omega_noise_sigma==0

def run(before):
    model=TriOctaPhaseLockModel(params)
    def wait(state):
        for _ in range(4096):
            model.step(state,p["dt"])
    rows=[]
    base=ModelState(axes*radius*bits[before])
    wait(base)
    current=read(base.Omega)
    assert current==before
    twin=deepcopy(base)
    wait(twin)
    for target in range(8):
        test=deepcopy(base)
        # Rotation between known labelled directions. No unturned twin used.
        turn=directions[target]/directions[current]
        test.Omega*=turn
        assert read(test.Omega)==target
        wait(test)
        held=read(test.Omega)
        assert held==target
        # Known previous angle required to undo. The twin is used only here
        # to grade the current state of the untouched trajectory.
        err=np.max(abs(test.Omega/turn-twin.Omega))
        zerr=np.max(abs(test.Z_vec-twin.Z_vec))
        score=np.max(abs(test.Omega-twin.Omega))
        test.Omega/=turn
        restored=read(test.Omega)
        assert restored==before and max(err,zerr)<1e-9
        rows.append([before,target,held,restored,int(err<1e-9),int(zerr<1e-9),int(score>1e-6)])
    return rows

if __name__=="__main__":
    with Pool(3) as pool:
        rows=[r for chunk in pool.map(run,range(8)) for r in chunk]
    text="source,target,held,restored,withinOmegaTolerance,withinZTolerance,absoluteStateChanged\n"
    text+="".join(",".join(map(str,r))+"\n" for r in rows)
    path=folder/"edit.csv"
    if "--write" in sys.argv:
        path.write_text(text,encoding="utf-8",newline="")
    else:
        assert path.read_text(encoding="utf-8")==text
    print(len(rows),"held and reversed,",sum(r[-1] for r in rows),"absolute changes")
