"""042 follow-up. Use the original portal engine only, with a time-matched no-turn control."""
import csv
from copy import deepcopy
from itertools import product
import numpy as np
from disconnect import DONORS, RECEIVERS, ANGLE, FLOOR
from probe import make_pair, pg
from baseline import ROOT, save

DURATIONS = (62, 63, 64, 65)
AGES = (1, 2, 3, 4)
LAG = 256
TIE = 16*np.finfo(float).eps
PREDICT = {W: next(k for k in AGES if (W+k)%4==0) for W in DURATIONS}


def free(q, b):
    # No donor, no amplitude gain, no mutual force. Keep B's local throat spring.
    q.engine_B.step(b, amp_mod=0., shell_force=-q.throat_k*(b.shell_h-pg.LN_PHI))


def write_states(pair,bit):
    s = deepcopy(pair)
    s.state_A.Omega *= np.exp(1j*bit*ANGLE)
    states = {}
    for w in range(1,max(DURATIONS)+1):
        s.step()
        if w in DURATIONS:
            states[w] = deepcopy(s.state_B)
    return states


def score(values):
    # Each element already carries its assigned sign.
    return (int((values>FLOOR).sum()),int((np.abs(values)<=FLOOR).sum()),int((values< -FLOOR).sum()))


def main():
    print("Preassigned ages",PREDICT,flush=True)
    timings,reset,matched = [],[],[]
    for i,j in product(range(len(DONORS)),range(len(RECEIVERS))):
        q=make_pair(DONORS[i],RECEIVERS[j],settle=2996)
        past=[]
        for _ in AGES:
            past.append(deepcopy(q.state_B))
            q.step()
        for delay in range(4):
            saved={k:deepcopy(past[-k]) for k in AGES}
            for b in saved.values():
                for _ in range(LAG):
                    free(q,b)
            prepared={bit:write_states(q,bit) for bit in (0,-1,1)}
            context=dict(donor=i,receiver=j,delay=delay)
            for w in DURATIONS:
                states={bit:deepcopy(t[w]) for bit,t in prepared.items()}
                for b in states.values():
                    for _ in range(LAG):
                        free(q,b)
                # Reference scores use only the twin and the pre-message snapshots.
                errors={k:saved[k].z_mem-states[0].z_mem for k in AGES}
                low=min(map(abs,errors.values()))
                closest=[k for k in AGES if abs(errors[k])<=low+TIE]
                matched.append((w,closest))
                for k in AGES:
                    for bit in (-1,1):
                        diff=states[bit].z_mem-saved[k].z_mem
                        timings.append(dict(**context,W=w,k=k,bit=bit,aligned=k==PREDICT[w],
                            best=k in closest,tied=len(closest)>1,error=errors[k],signal=diff))
            for bit in (-1,1):
                twin=deepcopy(prepared[0][64])
                intact=deepcopy(prepared[bit][64])
                once=deepcopy(intact)
                once.z_mem=twin.z_mem
                held=deepcopy(once)
                # Additional localization control. Reset only memory and the oscillator vector.
                omega=deepcopy(once)
                omega.Omega=twin.Omega.copy()
                predicted=0.
                for lag in range(LAG+1):
                    if lag:
                        held.z_mem=twin.z_mem
                        for b in (twin,intact,once,held,omega):
                            free(q,b)
                        predicted=.99*predicted+.01*(once.jeff_norm-twin.jeff_norm)
                    assert np.array_equal(intact.Omega,once.Omega) and np.array_equal(once.Omega,held.Omega)
                    assert omega.z_mem == twin.z_mem
                    row=dict(**context,bit=bit,lag=lag,normalized_J=once.jeff_norm-twin.jeff_norm,
                             convolution=predicted)
                    for name,b in zip(("intact","once","repeated","memory_and_omega"),(intact,once,held,omega)):
                        row[name+"_mem"]=b.z_mem-twin.z_mem
                        row[name+"_h"]=b.shell_h-twin.shell_h
                    reset.append(row)
            past.append(deepcopy(q.state_B))
            q.step()
    save("alignment_trials",timings)
    save("regeneration_trials",reset)
    summary=[]
    for w,k in product(DURATIONS,AGES):
        sub=[r for r in timings if r["W"]==w and r["k"]==k]
        e=np.abs([r["error"] for r in sub])
        signed=np.array([r["signal"]*r["bit"] for r in sub])
        ok,unread,wrong=score(signed)
        summary.append(dict(W=w,k=k,gap=w+k,aligned=k==PREDICT[w],median_error=np.median(e),
            max_error=np.max(e),best_of_48=sum(r["best"] for r in sub)//2,
            tied_of_48=sum(r["tied"] for r in sub)//2,correct=ok,unresolved=unread,wrong=wrong))
        print(w,k,"%.3g %.3g"%(np.median(e),np.max(e)),ok,unread,wrong)
    save("alignment_scores",summary)
    print("Unique minimum agrees",sum(kk==[PREDICT[w]] for w,kk in matched),"/",len(matched))
    scores=[]
    for lag in range(LAG+1):
        sub=reset[lag::LAG+1]
        assert len(sub)==96 and all(r["lag"]==lag for r in sub)
        for branch in ("intact","once","repeated","memory_and_omega"):
            for measure in ("mem","h"):
                values=np.array([r[branch+"_"+measure] for r in sub])
                bits=np.array([r["bit"] for r in sub])
                ok,unread,wrong=score(values*bits*(1 if measure=="mem" else -1))
                scores.append(dict(lag=lag,branch=branch,measure=measure,correct=ok,unresolved=unread,wrong=wrong,
                    median_plus=np.median(values[bits>0]),median_minus=np.median(values[bits<0]),
                    median_abs=np.median(abs(values)),min_abs=np.min(abs(values)),max_abs=np.max(abs(values))))
    save("regeneration_scores",scores)
    for branch in ("intact","once","repeated","memory_and_omega"):
        sub=[r for r in scores if r["branch"]==branch and r["measure"]=="mem"]
        full=[r["lag"] for r in sub if r["correct"]==96]
        print(branch, "full (start,end,count)", (min(full),max(full),len(full)) if full else None,
              "peak",max(r["correct"] for r in sub), "at 256",sub[-1]["correct"])
    residual=max(abs(r["once_mem"]-r["convolution"]) for r in reset)
    print("Convolution error",residual)
    assert residual<TIE
    keyed={(r["donor"],r["receiver"],r["delay"],r["bit"],r["lag"]):r for r in reset}
    with (ROOT/"disconnected_trials.csv").open() as handle:
        for r in csv.DictReader(handle):
            if int(r["lag"])>LAG:
                continue
            row=keyed[tuple(int(r[k]) for k in ("donor","receiver","timing","bit","lag"))]
            assert row["intact_mem"]==float(r["paired_mem"]) and row["intact_h"]==float(r["paired_h"])
    print("Intact branch matches all prior checkpoints through lag 256.")


if __name__=="__main__":
    main()
