"""A proposed unequal-radius code. Test against the same native TORMENT model."""
import sys
from multiprocessing import Pool
import numpy as np
from native import axes, folder, params, p, ModelState, TriOctaPhaseLockModel, decode

bits = np.array([[1 if mask & (1<<j) else -1 for j in range(3)] for mask in range(8)])
radius = np.array([1.,2.,3.])/np.sqrt(14.)
clock = bits @ (radius*axes)
directions = clock/abs(clock)
gap = np.rad2deg(np.abs(np.angle(directions[:,None]*directions.conj())))
np.fill_diagonal(gap,360)
assert gap.min()>1

def read(w, rotation=1):
    z = np.sum(w)
    if not np.isfinite(z) or abs(z)<1e-10:
        return -1
    score = (z*np.conj(directions*rotation)).real/abs(z)
    order = np.argsort(score)
    return int(order[-1]) if score[order[-1]]-score[order[-2]]>1e-10 else -1

def study(seed):
    model = TriOctaPhaseLockModel(params)
    rng = np.random.default_rng(seed)
    scale = rng.uniform(.8,1.2)
    common = np.exp(1j*rng.uniform(-np.pi,np.pi))
    individual = np.exp(1j*rng.uniform(-np.pi,np.pi,3))
    rows = []
    for noise in [0,.01,.10]:
        a = radius * scale * (1+rng.uniform(-noise,noise,3))
        for word in range(8):
            state = ModelState(bits[word]*axes*a)
            for t in range(4097):
                if t: model.step(state,dt=p["dt"])
                if t not in (0,1,12,120,4096): continue
                w = state.Omega
                decoded = read(w)
                assert read(w*common,common)==decoded
                if noise==0 and t==0: assert decoded==word
                # Intervention on the current state, with no new settling time.
                single = []
                if t in (0,4096):
                    for j in range(3):
                        tmp=w.copy()
                        tmp[j]*=-1
                        single.append(int(read(tmp)==(word^(1<<j))))
                rows.append([seed,noise,word,t,decoded,decode(w,axes),read(w*common),
                             read(w*individual),sum(single) if single else -1])
    return rows

if __name__=="__main__":
    with Pool(3) as pool:
        data = [r for chunk in pool.map(study,range(95100,95116)) for r in chunk]
    text = "seed,jitter,mask,tick,bearing,signs,staleCommon,independent,oneFlipCorrect\n" + "".join(
        ",".join(map(str,row))+"\n" for row in data)
    path = folder / "bearing.csv"
    if "--write" in sys.argv:
        path.write_text(text, encoding="utf-8", newline="")
    else:
        assert path.read_text(encoding="utf-8") == text
    print("Minimum separation", gap.min())
    for noise in (0,.01,.10):
        for t in (0,4096):
            rs=[r for r in data if r[1]==noise and r[3]==t]
            print(noise,t,len(rs),[sum(r[j]==r[2] for r in rs) for j in [4,5,6,7]],sum(r[8] for r in rs))
