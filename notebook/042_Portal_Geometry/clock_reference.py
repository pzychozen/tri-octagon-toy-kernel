"""Exploratory follow-up. Replace the matched no-message twin with B's own earlier state."""
from copy import deepcopy
import numpy as np
from itertools import product
from disconnect import DONORS, RECEIVERS, LAGS, FLOOR, make_pair, branch, save, read


def local_reference(engine, old, spring, target):
    """Run the stored state forward under B's own free dynamics, with no donor."""
    b = deepcopy(old)
    result = [read(b)]
    for _ in range(max(LAGS)):
        engine.step(b, amp_mod=0., shell_force=-spring*(b.shell_h-target))
        result.append(read(b))
    return np.array(result)[LAGS]


def main():
    from originals.portal_geometry import LN_PHI
    rows = []
    for i,j in product(range(len(DONORS)),range(len(RECEIVERS))):
        q = make_pair(DONORS[i],RECEIVERS[j],settle=2996)
        # Take the four snapshots before assigning the message.
        history = []
        for _ in range(4):
            history.append(deepcopy(q.state_B))
            q.step()
        for delay in range(4):
            null = branch(q,0)
            targets = {bit:branch(q,bit) for bit in (-1,1)}
            for age in (4,3,2,1):
                ref = local_reference(q.engine_B,history[-age],q.throat_k,LN_PHI)
                for bit in (-1,1):
                    for lag,state,old,twin in zip(LAGS,targets[bit],ref,null):
                        rows.append(dict(donor=i,receiver=j,timing=delay,bit=bit,age=age,
                                    lag=lag,mem=state[5]-old[5],ref_error=old[5]-twin[5]))
            history.append(deepcopy(q.state_B))
            q.step()
    save("clock_trials",rows)
    report = []
    for age,lag in product((4,3,2,1),LAGS):
        sample = [r for r in rows if r["age"]==age and r["lag"]==lag]
        v = np.array([r["mem"] for r in sample])
        bits = np.array([r["bit"] for r in sample])
        pred = np.sign(v)
        pred[abs(v)<=FLOOR] = 0
        report.append(dict(age=age,lag=lag,n=len(v),correct=np.sum(pred==bits),
                      unresolved=np.sum(pred==0),median_abs=np.median(abs(v)),
                      max_ref_error=max(abs(r["ref_error"]) for r in sample)))
    save("clock_scores",report)
    for r in report:
        if r["lag"] in (0,256,512):
            print(*r.values())


if __name__ == "__main__":
    main()
