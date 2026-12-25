"""Contrast between known origins. The observer uses labels to compute the means."""
import csv,sys
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB))
from seed_lab import starts,seeds

def group_metrics(v,name):
    q=v.reshape(3,40).mean(1)
    order=''.join('ABC'[k] for k in np.argsort(-q))
    return {**{name+'_'+c:m for c,m in zip('ABC',q)},name+'_order':order,name+'_cv':np.std(q)/np.mean(q)}

def run():
    rows=[]
    with (LAB/'data/placements.csv').open() as f: cases=list(csv.DictReader(f))
    for d in cases:
        i,m=int(d['case']),int(d['shuffle'])
        z=seeds(dict(case=i,shuffle=m,gate=300,layout='shuffle'),False)
        assert float(d['final'])==z['rows'][-1][5]
        rows.append(dict(case=i,shuffle=m,**group_metrics(starts()['r'][i],'initial'),
                         **group_metrics(z['final'],'direct'),**group_metrics(z['control'],'blocked')))
    with (LAB/'data/group_order.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
    for mode in ('initial','direct','blocked'):
        print(mode,'identical order',sum(r[mode+'_order']==r['initial_order'] for r in rows),
              'top preserved',sum(r[mode+'_order'][0]==r['initial_order'][0] for r in rows),
              'mean CV',np.mean([r[mode+'_cv'] for r in rows]))

if __name__=='__main__':run()
