"""Matched contact experiments. Rebuild data/exchange.csv without touching the lab library."""
import sys,csv
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB))
from seed_lab import seeds,ORIGIN

def run():
    rows=[]
    for i in range(12):
        for layout,k in [('original',300),('center',300)]+[('shuffle',k) for k in (0,1,5,30,150,300)]:
            z=seeds(dict(layout=layout,case=i,gate=k),False)
            a=np.array(z['rows'])
            end=dict(zip(z['columns'],a[-1]))
            start=dict(zip(z['columns'],a[0]))
            if layout=='shuffle' and k>0:
                assert end['total_transfer']>0 and end['active_edges']>0
            if k==0:assert np.array_equal(z['final'],z['control'])
            test=~z['train']
            y=ORIGIN[test]
            scores=[]
            for v in (z['final'],z['control']):
                mu=v[~test].reshape(3,20).mean(1)
                pred=np.argmin(abs(v[test,None]-mu),1)
                scores.append(float((pred==y).mean()))
            assert np.allclose(scores,[end['accuracy'],end['blocked']])
            rows.append(dict(case=i,seed=z['seed'],layout=layout,gate=k,initial=start['accuracy'],
               initial_cv=start['diversity'],final_cv=end['diversity'],final=end['accuracy'],
               frozen=end['frozen'],blocked=end['blocked'],blocked_frozen=end['blocked_frozen'],
               active_edges=int(end['active_edges']),total_transfer=end['total_transfer'],
               foreign=end['foreign'],response=end['response'],clipped=int(end['clip_count']),
               at_gate=a[k,5],frozen_at_gate=a[k,6],min_cross=int(a[1:,9].min())))
        print('Finished case',i,flush=True)
    with (LAB/'data/exchange.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    for layout,k in dict.fromkeys((r['layout'],r['gate']) for r in rows):
        block=[r for r in rows if (r['layout'],r['gate'])==(layout,k)]
        print(layout,k,'active min',min(r['active_edges'] for r in block))
        print({key:round(np.mean([r[key] for r in block]),5) for key in list(rows[0])[4:]})
if __name__=='__main__':run()
