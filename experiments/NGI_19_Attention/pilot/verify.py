"""Independently recompute three routes from raw trajectories and check the NGI 19 pilot."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import numpy as np
HERE = Path(__file__).resolve().parent

def read_trajectory(folder, seed, delay):
    sample = np.fromfile(folder / f"{seed}.bin", dtype='<f8').reshape(5000,9)
    x, y, z = sample[:,6:].T
    bearing = np.degrees(np.arctan2(y,x)) % 360
    # For this registered 30° replay, the lower gate opens on the even ticks.
    active = ((np.hypot(x,y)>1e-9) & (np.abs(z)>1e-9)
              & ((np.arange(len(z))%2)==(z>0)))
    near = np.floor((bearing-30+1e-10)/120).astype(int)%3
    omega = sample[:,:3] * np.exp(1j*sample[:,3:6])
    omega /= np.linalg.norm(omega,axis=1)[:,None]
    score = np.zeros(len(z))
    score[delay:] = np.abs(np.sum(omega[delay:].conj()*omega[:-delay],axis=1))**2
    cue = (2*np.abs(omega.sum(axis=1))**2/3-1)**2
    return np.flatnonzero(active).tolist(),near.tolist(),bearing.tolist(),score,cue

def route_events(data, delay, name):
    times, near, bearing, score, cue = data
    hits, meetings, flips = [], [], []
    turn = [-1,-1]
    arrivals = {}
    for tick in times:
        end = tick%2
        pin = arrivals.pop(tick,None)
        if pin is not None and abs((bearing[tick]-90-120*pin+180)%360-180)<=82+1e-9:
            hits.append(tick)
            if near[tick]==pin:
                meetings.append(tick)
                # Observer rules 3 and 2 share the upper target and differ below.
                positive = end==0 and (name=='side' or (cue if name=='local' else score)[tick]>=.99)
                target = 1 if positive else -1
                if target!=turn[end]:
                    flips.append(tick)
                    turn[end] = target
        arrivals[tick+delay]=(near[tick]+turn[end])%3
    return hits,[t for t in hits if score[t]>=.99],meetings,flips


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("samples", type=Path)
    ap.add_argument("--observer-dir", type=Path, default=HERE.parents[1] / "NGI_18_Encounter")
    args = ap.parse_args()
    output = subprocess.check_output(["node", str(HERE/"events.mjs"), str(args.samples), str(args.observer_dir)])
    counts = Counter()
    pairs = set()
    witness = {}
    windows = {}
    for row in output.splitlines():
        seed,d,probes,*routes = json.loads(row)
        assert (seed,d) not in pairs
        pairs.add((seed,d))
        data = read_trajectory(args.samples,seed,d)
        for name,route in zip(("side","verdict","local"),routes,strict=True):
            hit,good,meetings,flips = route_events(data,d,name)
            for label,observed,expected in zip(("hits","good","meetings","flips"),route,(hit,good,meetings,flips),strict=True):
                assert observed==sorted(expected),(seed,d,name,label)
                counts[label] += len(expected)
            counts["routes"] += 1
        if len(probes)==64:
            tag="initial" if seed<6100 else "replication" if seed<6164 else "g660" if seed<8110 else "fresh"
            stats=windows.setdefault((tag,d),{})
            own=set(routes[0][1])
            ticks=routes[0][0]
            for key in ["cue","only",*(f"p{i}" for i in range(8))]:
                w=stats.setdefault(key,Counter())
                paid=[]
                checks=0
                for left in range(0,64,8):
                    if key.startswith("p"):
                        paid.append(left+int(key[1]))
                        continue
                    for i in range(left,left+8):
                        if key=="cue" and i%8==7:
                            paid.append(i)
                            break
                        checks+=1
                        if probes[i][0]:
                            paid.append(i)
                            break
                for start in range(8,56):
                    caught=[i for i in paid if start<=i<start+4 and ticks[i] in own]
                    w.update(episodes=1,paid=len(paid),cueChecks=checks,
                        falseMixed=sum(probes[i][1] for i in paid if not start<=i<start+4),
                        falseEpisodes=int(any(probes[i][1] for i in paid)),
                        ticks=ticks[caught[0]]-ticks[start] if caught else 0,
                        detected=int(bool(caught)),right=len(caught))
        if seed==8166 and d==15:
            gained=sorted(set(routes[1][1])-set(routes[0][1]))
            witness = dict(gained=len(gained),first=gained[0],last=gained[-1],
                flips=[arr[3] for arr in routes], scores={str(t):float(data[3][t]) for t in routes[0][0][11:15]})
    assert len(pairs)==608
    metrics=0
    for (tag,d),stats in windows.items():
        file=f"fresh{d}.json" if tag=="fresh" else "study.json"
        w=json.loads((HERE/file).read_text())["windows"][tag]
        for key,counters in stats.items():
            for field,n in counters.items():
                assert n==w[key].get(field,0),(tag,d,key,field,n,w[key].get(field,0))
                metrics+=1
    summary = {}
    for d in (13,15,17):
        w=json.loads((HERE/f"fresh{d}.json").read_text())["windows"]["fresh"]
        c=w["cue"]
        assert c["paid"]==w["p7"]["paid"]==w["p0"]["paid"]
        summary[d] = dict(eligible=c["episodes"]//48,possible=c["possible"],
            detections={k:w[k]["detected"] for k in ["p0","p7","periodicMean","cue","only"]},
            extra_reads=c["paid"]-w["only"]["paid"],
            extra_false=c["falseMixed"]-w["only"]["falseMixed"])
    out=dict(seed_delays=len(pairs),matched_window_fields=metrics,matched_events=counts,seed8166=witness,fresh_windows=summary)
    expected=json.loads((HERE/"verified.json").read_text(encoding='utf8'))
    observed=out['seed8166'].pop('scores')
    baseline=expected['seed8166'].pop('scores')
    assert baseline.keys()==observed.keys()
    for t,score in observed.items():
        assert abs(score-baseline[t]) < 1e-12
    assert json.loads(json.dumps(out))==expected
    print('Verified',counts['routes'],'routes and',metrics,'window fields')

if __name__=="__main__":
    main()
