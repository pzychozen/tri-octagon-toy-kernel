"""Observer only. Record the two transverse bearings in Research 039's frame.
Use CMD with conda activate torment, then python -B projection_check.py.
"""
import csv, sys
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
LAB=HERE.parent/'TriOcta_Lab'
sys.path.insert(0,str(LAB))
import sims


def write(name,rows):
    with (HERE/name).open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0])
        out.writeheader()
        out.writerows(rows)


def inspect(seed):
    h=sims.history(dict(sims.BASE,g=.6668,eps=.0002,seed=seed))
    o=h['Omega'][-101:]
    power=abs(o)**2
    shares=power/power.sum(axis=1,keepdims=True)
    tv=.5*abs(np.diff(shares,axis=0)).sum(1)
    rows=[dict(seed=seed,step=i+1900,TV=tv[i]) for i in range(100)]
    stats=dict(seed=seed,TV=np.median(tv))
    for part,v in [('real',o.real),('imag',o.imag)]:
        a,b,c=v.T
        z=(a-b)/np.sqrt(2)+1j*(a+b-2*c)/np.sqrt(6)
        rel=abs(z)/np.linalg.norm(o,axis=1)
        good=rel>1e-10
        valid=good[:-1]&good[1:]
        stats[part+'_min_relative_length']=rel.min()
        stats[part+'_count']=valid.sum()
        unit=np.divide(z,abs(z),out=np.zeros_like(z),where=good)
        for m in [1,3,6,12]:
            # The unit phasor retains both quadratures. The chord ranges from 0 to 1.
            w=unit**m
            chord=abs(np.diff(w))*.5
            label=part+'_m'+str(m)
            stats[label]=np.median(chord[valid]) if valid.any() else np.nan
            for j,row in enumerate(rows):
                row[label]=chord[j] if valid[j] else ''
                row[label+'_cos']=w[j+1].real if good[j+1] else ''
    return stats,rows


if __name__=='__main__':
    with (LAB/'data/axis_study.csv').open() as f: cases=list(csv.DictReader(f))
    sub=[r for r in cases if float(r['velocity'])<.8]
    assert len(sub)==121
    out=[]
    for r in sub:
        seed=int(r['seed'])
        stats,rows=inspect(seed)
        assert abs(stats['TV']-float(r['full_one']))<1e-12
        if seed==24: write('seed24_bearings.csv',rows)
        out.append(stats)
    write('bearing_study.csv',out)
    for key in list(out[0])[1:]:
        a=[d[key] for d in out]
        print(key,'min, median, max',min(a),np.median(a),max(a))
    print('seed 24',out[[r['seed'] for r in out].index(24)])
