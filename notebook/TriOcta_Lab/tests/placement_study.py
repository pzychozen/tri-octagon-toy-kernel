"""Repeat continuous exchange on the same 12 families in six placements.
The preparation, not the glyph or placement, is the replication unit.
"""
import csv,sys
from pathlib import Path
import numpy as np
LAB=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(LAB))
from seed_lab import seeds, ORIGIN, starts


def run():
    rows=[]
    for i in range(12):
        for m in range(38,44):
            z=seeds(dict(layout='shuffle',gate=300,shuffle=m,case=i),False)
            end=dict(zip(z['columns'],z['rows'][-1]))
            assert end['total_transfer']>0 and end['active_edges']>0
            train=z['train']
            def correct(v,ref):
                means=ref[train].reshape(3,20).mean(1)
                return (np.argmin(abs(v[:,None]-means),1)==ORIGIN)
            read=correct(z['final'],z['final'])
            fixed=correct(z['final'],starts()['r'][i])
            control=correct(z['control'],z['control'])
            counts={}
            for name,selected in [('received',z['received']>0),('majority',z['foreign']>=.5)]:
                test=selected&~train
                counts[name+'_total']=int(selected.sum())
                counts[name+'_test']=int(test.sum())
                for key,value in [('correct',read),('frozen',fixed),('blocked',control)]:
                    counts[name+'_'+key]=int(value[test].sum())
            rows.append(dict(case=i,seed=z['seed'],shuffle=m,initial=z['rows'][0][5],
                final=end['accuracy'],frozen=end['frozen'],blocked=end['blocked'],
                blocked_frozen=end['blocked_frozen'],active_edges=end['active_edges'],
                total_transfer=end['total_transfer'],foreign=end['foreign'],clipped=end['clip_count'],
                min_received=z['received'].min(),min_exposure=z['exposure'].min(),
                min_foreign=z['foreign'].min(),max_foreign=z['foreign'].max(),**counts))
        print('Finished',i,flush=True)
    with (LAB/'data/placements.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
    for key in ('final','frozen','blocked','blocked_frozen'):
        a=np.array([r[key] for r in rows]).reshape(12,6)
        print(key,'by placement',a.mean(0),'by group',a.mean(1),'overall',a.mean())

if __name__=='__main__':run()
