"""Compare both implementations and, when available, the author's eight archived arrays."""
import sys
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from catalog import defaults
from experiment import initial, trajectory, observe
from model_core import TriOctaPhaseLockModel
from kernel_torment import TriOctaPhaseLockModel as Torment
import reference_core as ref
from diagnose_bottom_lid import summarize_run

assert TriOctaPhaseLockModel.step is Torment.step
source=Path(sys.argv[1]) if len(sys.argv)>1 else None
for i,g in enumerate([.66,.6625,.665,.6675]):
    for j,lam in enumerate([0.,.02]):
        p=defaults("live")|dict(g=g,lambda_phase=lam)
        h=trajectory(p)
        s=ref.ModelState(initial(24))
        with np.errstate(all="ignore"):
            expected=ref.TriOctaPhaseLockModel(ref.ModelParams(g=g,eps=.003,lambda_phase=lam)).run(s,5000,.02)
            for k,v in expected.items():
                if k!="_meta":
                    np.testing.assert_array_equal(h[k],v,err_msg=k)
            report=summarize_run(h)
        label=f"g={g:.4f} λ={lam:.2f} Δ={report['macro_minus_chiral_mean']:.8f} last={report['finite_last_step']}"
        if source:
            file=next((source/f"bottom_{i*2+j+1}").glob("*_alignment_arrays.npz"))
            with np.load(file,allow_pickle=False) as data:
                diff=[]
                for k in data.files:
                    if k=="macro_minus_chiral":
                        v=h["dot_vec_macro"]-h["dot_vec_chiral"]
                    elif k in h: v=h[k]
                    else: raise AssertionError(k)
                    np.testing.assert_allclose(v,data[k],rtol=0,atol=1e-14,equal_nan=True,err_msg=k)
                    np.testing.assert_array_equal(np.isfinite(v),np.isfinite(data[k]))
                    if not np.array_equal(v,data[k],equal_nan=True):
                        a,b=v,data[k]
                        good=np.isfinite(a)&np.isfinite(b)
                        diff.append((k,float(np.max(abs(a[good]-b[good]))),int(np.sum(np.isfinite(a)!=np.isfinite(b)))))
                print(label,"archive differs:" if diff else "archive exact",diff)
        else:
            print(label)
print("All eight histories match the desktop v4.0 code in this environment.")
