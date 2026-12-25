"""Trial-level audit of peaks in the unrounded 042 CSVs and the 50-digit replay."""
import csv
from pathlib import Path
from collections import Counter
import numpy as np

HERE = Path(__file__).resolve().parent
names = ("original", "swapped", "separation")
records = []
for grid in ("original", "fresh"):
    traces = np.genfromtxt(HERE/(grid+"_traces.csv"), delimiter=",", names=True).reshape(96,257)
    with np.load(HERE/(grid+"_check.npz")) as ref:
        replay = ref["high_precision_deltas"][:,:3,:,2]
    csv_values = np.stack([traces[k] for k in ("normal_memory","swapped_memory","change_memory")],axis=1)
    assert np.array_equal(traces["tick"],np.tile(np.arange(257),(96,1)))
    assert np.array_equal(csv_values[:,1]-csv_values[:,0],csv_values[:,2])
    assert np.array_equal(replay[:,2],traces["change_memory_50d"])
    for source, values in [("csv",csv_values),("replay",replay)]:
        a,b,_ = values[:,:,1:].transpose(1,0,2)
        hits = ((a*b>0)&(np.abs(b)>np.abs(a)))
        print(grid, source, int(hits.sum()),"/",hits.size,"stronger with same sign")
        assert hits.all()
        for j,name in enumerate(names):
            ab = np.abs(values[:,j])
            peaks = np.max(ab,axis=1)
            seconds = np.partition(ab,-2,axis=1)[:,-2]
            gaps = peaks-seconds
            ticks = ["/".join(map(str,np.flatnonzero(y==v))) for y,v in zip(ab,peaks)]
            print(name,dict(Counter(ticks)), "min gap", min(gaps), "min relative gap",min(gaps/peaks))
            for i, r in enumerate(traces[:,0]):
                records.append([grid,source,i,r["donor"],r["receiver"],int(r["delay"]),int(r["turn_sign"]),
                                name,ticks[i],peaks[i],gaps[i],gaps[i]/peaks[i]])
    print("Max engine error by trace",np.max(abs(csv_values-replay),axis=(0,2)))
with (HERE/"peaks.csv").open("w",newline="",encoding="utf-8") as f:
    w = csv.writer(f)
    w.writerow("grid source trial donor receiver delay sign trace peak_ticks peak_abs gap_to_runner_up relative_gap".split())
    w.writerows(records)
