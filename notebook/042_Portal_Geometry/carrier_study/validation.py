"""Validation on fresh pairs. Choices fixed after discovery on the first 96 cases.
Use the same phase and gain, W=64, vary both offsets, both signs and the four clock residues.
Check the 1e-9 inverted log contrast and 1e-14 inverted small memory readout at lag 23.
A paired 50-digit calculation checks the free response assuming exact phase alignment at the cut.
"""
from itertools import product
from decimal import Decimal as D, localcontext
import numpy as np
from experiment import HERE, make_pair, free, write_states, combine, contrast, S, save

D2 = [-.053,-.008,.056]
B2 = [-.047,-.025,.009,.049]
CUTOFF=1e-14
LAG=23

def amplitudes(z):
    return [(D(float(a.real))**2+D(float(a.imag))**2).sqrt() for a in z]

def length(r):
    return sum(x*x for x in r).sqrt()

def rescale(r,n):
    f=n/length(r)
    return [x*f for x in r]

def tick(r):
    # Exact on the aligned positive ray. The mean-phase correction vanishes.
    total=sum(r)
    a=[x+x*(k-x*x)/20+(total-3*x)/5 for x,k in zip(r,[D(1),D("1.08"),D("1.24")])]
    assert min(a)>0
    return a

def bounded(r,s):
    j=s*r[0]*r[1]*r[2]
    return j/(1+abs(j))

def precision():
    with np.load(HERE/'traces.npz') as f:
        arc={k:f[k] for k in ('params','original','delta')}
    rows=[]
    with localcontext() as ctx:
        ctx.prec=50
        for i,(x,twin,_) in enumerate(arc["original"]):
            bit=int(arc["params"][i,-1])
            ref=amplitudes(twin)
            s=D(float(twin[0].imag))/ref[0]
            z=rescale(amplitudes(x),length(ref))
            clamp=list(z)
            m=mc=D(0)
            assert abs(length(z)-length(ref))<D("1e-47")
            for lag in range(1,257):
                ref=tick(ref)
                z=tick(z)
                # Additional intervention, outside historical dynamics. Re-match norm before each J.
                clamp=rescale(tick(clamp),length(ref))
                u=bounded(ref,s)
                m=(99*m+(bounded(z,s)-u))/100
                mc=(99*mc+(bounded(clamp,s)-u))/100
                rows.append(dict(trial=i,bit=bit,lag=lag,decimal_free=float(m),decimal_clamped=float(mc),
                                 free_norm_diff=float(length(z)-length(ref)),max_angle_spread=max(abs(np.angle(twin/twin[0]))),
                                 abs_error=abs(float(m)-arc["delta"][i,S,lag,0])))
    save("precision",rows)
    print("Largest 50-digit discrepancy",max(r['abs_error'] for r in rows))
    assert max(r['abs_error'] for r in rows)<2.e-15
    print("Maximum twin phase spread",max(r['max_angle_spread'] for r in rows))
    for lag in [1,2,3,21,23,64,138,256]:
        take=rows[lag-1::256]
        for k in ("decimal_free","decimal_clamped","free_norm_diff"):
            y=np.array([r[k]*r['bit'] for r in take])
            print(lag,k,'median signed',np.median(y),'min abs',min(abs(y)),'opposite above 1e-14',sum(y< -CUTOFF))
    return rows

def fresh():
    result=[]
    for i,j in product(range(3),range(4)):
        pair=make_pair(D2[i],B2[j])
        for delay in range(4):
            twin=write_states(pair,0)[64]
            y=twin.Omega
            before=pair.state_B.Omega
            for bit in (-1,1):
                x=write_states(pair,bit)[64].Omega
                z=combine(x,y,S)
                v=combine(x,y,1)
                # Only the three prespecified lags 0 (shape), 23 (memory) and 64 (free evolution) are logged.
                from copy import deepcopy
                frames=[deepcopy(twin) for _ in range(4)]
                for f,a in zip(frames,[y,z,v,x]):
                    f.Omega=a.copy()
                row=dict(donor=D2[i],receiver=B2[j],delay=delay,bit=bit,
                         ratio_twin=contrast(x)-contrast(y),ratio_pre=contrast(x)-contrast(before))
                for lag in range(1,65):
                    for f in frames:free(pair,f)
                    if lag in [LAG,64]:
                        for name,s in zip(("shape","norm","full"),frames[1:]):
                            row[name+str(lag)]=s.z_mem-frames[0].z_mem
                result.append(row)
            pair.step()
    save('fresh',result)
    for name,floor,polarity in [('ratio_twin',1e-9,-1),('ratio_pre',1e-9,-1),
                                 ('shape23',CUTOFF,-1),('shape23',1e-9,1),('norm23',1e-9,1),('full23',1e-9,1)]:
        y=np.array([r[name]*r['bit']*polarity for r in result])
        print('fresh',name,floor,'correct, blank, wrong',sum(y>floor),sum(abs(y)<=floor),sum(y< -floor),'min, max',min(y),max(y))
    assert len(result)==96

if __name__=="__main__":
    precision()
    fresh()
