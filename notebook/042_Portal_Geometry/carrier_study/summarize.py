"""Summarize trial-level effects independently of any graphical displays."""
import csv
import numpy as np
from experiment import HERE,save,LABELS,FLOOR
a=np.load(HERE/"traces.npz")
bits=a["params"][:,3]
delta=a["delta"]
M=delta[:,:,:,0]
controls=a['controls']
full=M[:,15]
assert not np.any(M[:,:,0])
assert abs(a["controls"][:,1]).max()<1e-14
with (HERE/"cut.csv").open() as f:
    cut=list(csv.DictReader(f))
def values(col):
    return np.array([float(r[col]) for r in cut])
def stats(x):
    return np.min(abs(x)),np.median(abs(x)),np.max(abs(x))
def scores(y,f):
    return np.sum(y>f,axis=0),np.sum(abs(y)<=f,axis=0),np.sum(y< -f,axis=0)
def spans(ok):
    v=np.flatnonzero(ok)
    if not len(v):return ''
    return ' / '.join(f"{s[0]}-{s[-1]}" for s in np.split(v,np.flatnonzero(np.diff(v)>1)+1))

summary=[]
print("Cut differences vs twin. Sign counts for positive/negative product with bit at 1e-9")
for col in list(cut[0])[5:]:
    y=values(col)
    print(col, "  ".join(f"{t:.5g}" for t in stats(y)),scores(y*bits,FLOOR))
    summary.append(dict(feature=col,min_abs=stats(y)[0],median_abs=stats(y)[1],max_abs=stats(y)[2],
                        positive=np.sum(y*bits>FLOOR),negative=np.sum(y*bits< -FLOOR),unresolved=np.sum(abs(y)<=FLOOR)))
save("features",summary)
print("Peak of median |M|. Fixed sign, opposite sign and unresolved")
summary,measures,windows=[],[],[]
for mask,name in enumerate(LABELS+["unit_shape","scale_sham"]):
    y=M[:,mask] if mask<16 else a['controls'][:,mask-16]
    signed=y*bits[:,None]
    med=np.median(abs(y),axis=0)
    t=int(np.argmax(med))
    ok,tie,rev=scores(signed,FLOOR)
    ratio=np.sum(y*full)/np.sum(full**2)
    print(name,t,f"{med[t]:.6g}",f"{np.max(abs(y)):.6g}","peak matched / unresolved / opposite",
          *scores(signed[:,t],FLOOR),"projection",f"{ratio:.10g}","perfect",spans(ok==96))
    summary.append(dict(label=name,mask=mask if mask<16 else '',peak_lag=t,peak_median_abs=med[t],
                        max_abs=np.max(abs(y)),projection=ratio,correct_peak=ok[t],wrong_peak=rev[t],unresolved_peak=tie[t],
                        full_correct_lags=spans(ok==96)))
    for f in [FLOOR,1e-10,1e-11,1e-12,1e-13,1e-14]:
        right,unresolved,wrong=scores(signed,f)
        windows.append(dict(label=name,threshold=f,best_correct=max(right),best_reversed=max(wrong),
                      perfect=spans(right==96),all_reversed=spans(wrong==96),max_unresolved=max(unresolved)))
        if name in ("shape","unit_shape"):
            print(f,"best",max(right),max(wrong),"windows",spans(right==96),spans(wrong==96))
    for lag in range(y.shape[1]):
        measures.append(dict(label=name,lag=lag,positive_median=np.median(y[bits>0,lag]),
            negative_median=np.median(y[bits<0,lag]),median_abs=med[lag],
            min_abs=min(abs(y[:,lag])),max_abs=max(abs(y[:,lag])),
            correct=ok[lag],wrong=rev[lag],unresolved=tie[lag]))
save("summary",summary);save("lag_scores",measures);save("thresholds",windows)
for mask in (1,2,3,10,15):
    print(LABELS[mask],"lag, signed median of M, J, norm, log ratio, normalized J")
    for lag in (0,1,2,3,8,16,23,64,138,256):
        print(lag,' '.join(f'{x:.5g}' for x in np.median(bits[:,None]*delta[:,mask,lag],axis=0)[[0,1,3,4,5]]))
print("Amplitude vs full, L2 relative error",np.linalg.norm(M[:,3]-full)/np.linalg.norm(full))
print("Norm vs full, L2 relative error",np.linalg.norm(M[:,1]-full)/np.linalg.norm(full))
print("Scale + shape interaction max",np.max(abs(M[:,1]+M[:,2]-M[:,3])))
print("Shape vs relative geometry maximum discrepancy",np.max(abs(M[:,2]-M[:,10])))
print("Shape vs normalized geometry maximum discrepancy",np.max(abs(M[:,2]-M[:,14])))
print("Max sign error in shape null",np.max(abs(a['controls'][:,1])))
# A compact portable signed record for the six cases, the shape-only split and its null.
with (HERE/"memory_traces.csv").open("w",newline="") as f:
    w=csv.writer(f)
    keep=[0,1,2,3,4,8,10,12,14,15]
    w.writerow(["trial","donor","receiver","delay","bit","lag",*[LABELS[j] for j in keep],"unit_shape","scale_sham"])
    for k,idx in enumerate(a["params"]):
        for lag in range(y.shape[1]):
            w.writerow([k,*idx,lag,*M[k,keep,lag],*controls[k,:,lag]])
