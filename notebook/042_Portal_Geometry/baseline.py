"""Checks on the historical portal. No changes to archived source files."""
from copy import deepcopy
import math
import csv
from pathlib import Path
import numpy as np
from originals import portal_geometry as pg

ROOT = Path(__file__).resolve().parent


def save(name, rows):
    with (ROOT / (name + ".csv")).open("w", encoding="utf8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def baseline():
    rows = []
    for alpha, mk in [(.03, .1), (0., .1), (0., 0.)]:
        pair = pg.PortalSystem(coupling_amp=alpha, mutual_k=mk)
        hist = []
        for i in range(6000):
            c = pair.step()
            a, b = pair.state_A, pair.state_B
            intrinsic = np.linalg.norm(np.cross(a.Omega.real, a.Omega.imag))
            hist.append(dict(step=i+1, a_j=a.jeff, b_j=b.jeff, a_k=a.kappa, b_k=b.kappa,
                             a_h=a.shell_h, b_h=b.shell_h, a_p=c["prox_A"], b_p=c["prox_B"],
                             intrinsic=intrinsic, max_err=np.max(abs(a.Omega.conj()-b.Omega)),
                             cancellation=c["trapping"], center=c["identity"], energy=c["energy"]))
        if alpha:
            save("default_aligned", hist)
        x = {k: np.array([r[k] for r in hist]) for k in hist[0]}
        l = slice(-1000, None)
        assert np.all(x["a_j"]>0) and np.all(x["b_j"]<0)
        assert np.max(abs(x["a_j"]+x["b_j"])) == 0
        rows.append(dict(alpha=alpha, mutual_k=mk, max_conjugacy_error=x["max_err"].max(),
                         max_intrinsic=x["intrinsic"].max(), s5_samples=np.sum(x["center"]==5),
                         min_trapping=x["cancellation"].min(), mean_A_j=x["a_j"][l].mean(),
                         mean_B_j=x["b_j"][l].mean(), mean_A_h=x["a_h"][l].mean(),
                         mean_B_h=x["b_h"][l].mean(), std_A_h=x["a_h"][l].std(),
                         mean_center=x["energy"][l].mean(), std_center=x["energy"][l].std(),
                         mean_norm_sum=(x["a_k"]+x["b_k"])[l].mean(),
                         mean_gate=(x["a_p"]*x["b_p"])[l].mean()))
    save("baselines", rows)
    for row in rows:
        print(row)


def sign_check():
    eng = pg.TriOctaEngine()
    a = pg.GeoState(Omega=np.array([1.,1j,1.],dtype=complex))
    b = a.create_antimatter()
    rows = []
    for i in range(11):
        rows.append(dict(tick=i, J_A=a.jeff,J_B=b.jeff, max_error=np.max(abs(a.Omega.conj()-b.Omega))))
        eng.step(a)
        eng.step(b)
    save("birth_sign", rows)
    assert rows[0]["J_A"] < 0 < rows[-1]["J_A"] and max(r["max_error"] for r in rows) == 0
    print(rows[:4])


def translate():
    p = pg.PortalSystem()
    q = deepcopy(p)
    shift = math.log(2.) - pg.LN_PHI
    q.state_A.shell_h += shift
    q.state_B.shell_h += shift
    target = pg.LN_PHI
    diffs = []
    for _ in range(3000):
        c = p.step()
        try:
            pg.LN_PHI = target + shift
            d = q.step()
        finally:
            pg.LN_PHI = target
        diffs.append((abs(p.state_A.shell_h + shift - q.state_A.shell_h),
                      abs(p.state_B.shell_h + shift - q.state_B.shell_h),
                      abs(c["energy"] - d["energy"]),
                      max(np.max(abs(s.Omega-t.Omega)) for s,t in
                          [(p.state_A,q.state_A),(p.state_B,q.state_B)])))
    print("Max shift residuals hA hB center Omega", np.max(diffs, axis=0))
    assert np.max(diffs) < 1e-12


if __name__ == "__main__":
    baseline()
    sign_check()
    translate()
