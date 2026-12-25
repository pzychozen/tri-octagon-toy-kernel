"""Independent 50-digit post-cut calculation of all four complex histories per case.
Retains the twin's actual phases, including any small misalignment in the saved cuts.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import csv
import numpy as np

HERE = Path(__file__).resolve().parent
K = tuple(map(D, ("1", "1.08", "1.24")))
EPS, G, L, A, C = map(D, (".05", ".2", ".001", ".99", ".01"))


def lengths(z):
    return [(x*x+y*y).sqrt() for x,y in z]


def mask2(x, y):
    # Reconstruct relative magnitudes from the recorded double inputs at 50 digits.
    r, t = lengths(x), lengths(y)
    scale = (sum(a*a for a in t)/sum(a*a for a in r)).sqrt()
    return [(u*a*scale/b, v*a*scale/b) for (u,v),a,b in zip(y,r,t)]


def step(z, r):
    # Mean direction of the three unit phasors. No common-ray approximation.
    u = sum(x/a for (x,y),a in zip(z,r))
    v = sum(y/a for (x,y),a in zip(z,r))
    h = (u*u+v*v).sqrt()
    assert h > 0
    sx, sy = map(sum, zip(*z))
    out = []
    for (x,y), a, k in zip(z,r,K):
        p = 1 + EPS*(k-a*a) - 3*G - L
        out.append((p*x+G*sx+L*a*u/h, p*y+G*sy+L*a*v/h))
    return out


def trace(z):
    # Initial M is identical in all four histories. Its .99**t multiple cancels.
    m = D(0)
    rows = []
    for t in range(257):
        (a,b),(c,d),(e,f) = z
        j = (a*c+b*d)*f + (b*c-a*d)*e
        if t:
            m = A*m + C*j/(1+abs(j))
        r = lengths(z)
        rows.append(((r[2]/r[0]).ln(), j, m))
        if t < 256:
            z = step(z,r)
    return np.array(rows, dtype=object)


def check(name):
    with np.load(HERE/(name+".npz")) as f:
        params, cuts, diff, raw = (f[k] for k in ("params", "cuts", "diff", "raw"))
    rows = []
    for i, cut in enumerate(cuts):
        x, y = [[(D(float(w.real)), D(float(w.imag))) for w in z] for z in cut]
        if i%2 == 0:
            t0, tp = trace(y), trace(y[::-1])
        else:
            assert np.array_equal(cut[1], cuts[i-1,1])
        b = mask2(x,y)
        orig, swap = trace(b)-t0, trace(b[::-1])-tp
        assert abs(orig[0,0]+swap[0,0]) < D('1e-46')
        assert abs(orig[0,1]-swap[0,1]) < D('1e-46')
        rows.append(np.array([orig,swap,swap-orig,tp-t0], dtype=float))
    hp = np.array(rows)
    actual = np.stack((diff[:,0],diff[:,1],diff[:,1]-diff[:,0],raw), axis=1)
    error = abs(hp-actual).max(axis=(0,2))
    print(name, "max |50 digits - engine| (original, swapped, difference, twin) x (log, J, M)")
    print(error)
    assert error.max() < 5e-15
    np.savez_compressed(HERE/(name+"_check.npz"), high_precision_deltas=hp)
    for arr in (hp,actual):
        signed = arr * params[:,3,None,None,None]
        assert (signed[:,0,0,0] < -1e-9).all() and (signed[:,1,0,0] > 1e-9).all()
        assert (signed[:,2,1,1] < 0).all()
        assert (signed[:,:3,1:,2] < 0).all()
        assert abs(arr[:,:3,:,2]).max() < 1e-9
    print("Smallest memory separation after cut", abs(hp[:,2,1:,2]).min())
    print("Largest absolute memory change", abs(hp[:,:3,:,2]).max())
    print("Smallest |J separation| at tick 1", abs(hp[:,2,1,1]).min())
    print("Largest original and swapped median abs memory at", 
          np.argmax(np.median(abs(hp[:,:2,:,2]),axis=0), axis=1))
    for t in [1,21,23,256]:
        ratio = hp[:,1,t,2]/hp[:,0,t,2]
        print(t, "swapped/base M ratios", ratio.min(),np.median(ratio),ratio.max(),
              "smallest abs M difference",abs(hp[:,2,t,2]).min())
    return hp, actual, params


def export(name, hp, actual, params):
    labels = [prefix+'_'+q for prefix in ('normal','swapped','change','twin_shift')
              for q in ('log_ratio','J','memory')]
    with (HERE/(name+"_traces.csv")).open('w',newline='') as f:
        out = csv.writer(f)
        out.writerow(["trial","donor","receiver","delay","turn_sign","tick",*labels,
                      "change_memory_50d","change_J_50d"])
        for i,(a,b,d,s) in enumerate(params):
            for t in range(257):
                out.writerow([i,a,b,int(d),int(s),t,*actual[i,:,t,:].flat,hp[i,2,t,2],hp[i,2,t,1]])
    with (HERE/(name+"_medians.csv")).open('w',newline='') as f:
        out = csv.writer(f)
        out.writerow(["tick",*labels,"M_gain_min","M_gain_median","M_gain_max"])
        signed = hp.copy()
        signed[:,:3] *= params[:,3,None,None,None]
        for t in range(257):
            gain = hp[:,1,t,2]/hp[:,0,t,2] if t else None
            out.writerow([t,*np.median(signed[:,:,t,:],axis=0).flat,
                          *([gain.min(),np.median(gain),gain.max()] if t else ['']*3)])


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 50
        for label in ("original","fresh"):
            export(label, *check(label))
