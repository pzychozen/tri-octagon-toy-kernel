"""Inspect the initial factorization and the split between shape and scale during free evolution."""
import numpy as np
from experiment import HERE,save,combine,S,N
with np.load(HERE/"traces.npz") as f:
    pairs=f["original"]
    bits=f["params"][:,3]
    states=f["delta"]

def J(z):
    return (z[0]*z[1].conjugate()*z[2]).imag
def ratio(z):
    return np.log(abs(z[2])/abs(z[0]))
def scale(z):
    return np.linalg.norm(z)

rows=[]
for i,(a,b,before) in enumerate(pairs):
    z=combine(a,b,S)
    sign=int(bits[i])
    shape=np.abs(a)/scale(a)
    twin=np.abs(b)/scale(b)
    diff=ratio(shape)-ratio(twin)
    ps=np.prod(shape)-np.prod(twin)
    # J with the phase factors fixed to the unturned twin.
    js=J(b)*ps/np.prod(twin)
    jn=J(b)*np.expm1(3*np.log(scale(a)/scale(b)))
    assert abs(js-(J(z)-J(b)))<1e-15
    assert abs(jn-(J(combine(a,b,N))-J(b)))<1e-15
    assert abs(diff-(ratio(a)-ratio(before)))<16*np.finfo(float).eps
    assert -sign*diff>1.e-9 and sign*ps>0 and J(b)<0
    rows.append(dict(trial=i,sign=sign,ratio_turn=ratio(a),ratio_base=ratio(b),ratio_pre=ratio(before),
                        ratio_delta_normalized=diff,product_delta=ps,J_base=J(b),J_norm_effect=jn,
                        J_shape_effect=js,scale_delta=scale(a)-scale(b),shape_scale_next=states[i,2,1,3],
                        shape_memory_23=states[i,2,23,0],full_memory_23=states[i,15,23,0]))
save("relationships",rows)
print("Max normalized vs raw contrast difference",max(abs(r['ratio_delta_normalized']-(r['ratio_turn']-r['ratio_pre'])) for r in rows))
for k in ("ratio_turn","ratio_base","ratio_delta_normalized","product_delta","J_base","J_norm_effect",
          "J_shape_effect","shape_scale_next","shape_memory_23","full_memory_23"):
    v=np.array([r[k] for r in rows])
    print(k,"signed median",np.median(v*bits),"positive",min(v[bits>0]),max(v[bits>0]),"negative",min(v[bits<0]),max(v[bits<0]))
print("Ratio of median absolute shifts at lag 23",np.median(abs(states[:,15,23,0]))/np.median(abs(states[:,2,23,0])))
print("Maximum phase only at lag 23",max(abs(states[:,12,23,0])))
print("Errors at cut direct with assigned signs", np.sum(bits*np.array([r['ratio_delta_normalized'] for r in rows])>=-1e-9))
print("Check both bits with same pre state and no-turn readout")
for i in range(0,len(rows),2):
    assert rows[i]['ratio_pre']==rows[i+1]['ratio_pre']==rows[i]['ratio_base']==rows[i+1]['ratio_base']
print("Shape vs norm corr across the paired trials",np.corrcoef([r['scale_delta'] for r in rows],[r['ratio_delta_normalized'] for r in rows])[0,1])
print("Which way does full log ratio move after release?")
for t in (0,1,2,3,4,8):
    a=bits*states[:,15,t,4]
    print(t,"opposite",sum(a<0),"same",sum(a>0),"above 1e-9",sum(np.abs(a)>1.e-9))
