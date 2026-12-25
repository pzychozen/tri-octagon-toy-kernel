"""Fresh angle pairs and four injection times. After tick 64 both cross terms are zero."""
from copy import deepcopy
from itertools import product
import numpy as np
from originals import portal_geometry as pg
from probe import WRITE, make_pair, phase, read, save

DONORS = [-.044,.003,.047]
RECEIVERS = [-.052,-.019,.018,.054]
LAGS = [0,4,16,32,64,128,256,512]
ANGLE = .025
FLOOR = 1.e-9


def branch(base, bit):
    sim = deepcopy(base)
    sim.state_A.Omega *= np.exp(1j*bit*ANGLE)
    for _ in range(WRITE):
        sim.step()
        assert sim.state_A.jeff > 0 and sim.state_B.jeff < 0
    b = sim.state_B
    result = [read(b)]
    # No A or playback in this loop. Keep only B's own throat spring.
    for _ in range(max(LAGS)):
        sim.engine_B.step(b, amp_mod=0., shell_force=-sim.throat_k*(b.shell_h-pg.LN_PHI))
        assert b.jeff < 0
        result.append(read(b))
    return np.array(result)[LAGS]


def main():
    refs = phase(pg.PortalSystem().state_B) - np.array(RECEIVERS)
    rows = []
    for i,j in product(range(len(DONORS)),range(len(RECEIVERS))):
        q = make_pair(DONORS[i],RECEIVERS[j])
        for delay in range(4):
            null = branch(q,0)
            pre = read(q.state_B)
            for bit in (-1,1):
                changed = branch(q,bit)
                for lag,target,reference in zip(LAGS,changed,null):
                    origin = int(np.argmin(abs(refs-target[3])))
                    rows.append(dict(donor=i,receiver=j,timing=delay,bit=bit,lag=lag,
                            origin=origin,angle_error=target[3]-pre[3],
                            paired_k=target[0]-reference[0],paired_h=target[1]-reference[1],
                            paired_ratio=target[2]-reference[2],paired_mem=target[5]-reference[5],
                            own_mem=target[5]-pre[5]))
            q.step()
    save("disconnected_trials",rows)
    summary = []
    for lag in LAGS:
        sample = [r for r in rows if r["lag"]==lag]
        for field in ("paired_k","paired_h","paired_ratio","paired_mem","own_mem"):
            y = np.array([r[field] for r in sample])
            assigned = np.array([r["bit"] for r in sample])
            pred = np.sign(y)*(1 if "mem" in field else -1)
            pred[abs(y)<=FLOOR] = 0
            summary.append(dict(lag=lag,measure=field,n=len(sample),
                    correct=np.sum(pred==assigned),unresolved=np.sum(pred==0),
                    origin=sum(r["origin"]==r["receiver"] for r in sample),
                    median_abs=np.median(abs(y)),min_abs=np.min(abs(y)),max_abs=np.max(abs(y))))
    save("disconnected_scores",summary)
    for r in summary:
        if "mem" in r["measure"] or r["lag"] in (0,4):
            print(*r.values())


if __name__ == "__main__":
    main()
