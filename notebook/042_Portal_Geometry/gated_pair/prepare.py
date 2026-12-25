from model import *
SEED=42043044
rng=np.random.default_rng(SEED)
# 16 crossed counter cells, 16 calibration and 32 independent test blocks.
i=np.arange(768)
a=i%4
b=i//4%4
offsets=rng.uniform(-.06,.06,size=(2,len(i)))
order=rng.choice([-1,1],size=len(i))
out=dict(a=a,b=b,offsets=offsets,order=order)
rows=[]
for side,offset,clock in [('A',offsets[0],a),('B',offsets[1],b)]:
    for mode in MODES:
        q=prepare(offset,clock,side,mode)
        for k in ('x','h','v','m','c'):out[side+mode+k]=getattr(q,k)
        print(side,mode, q.fields()[:1],flush=True)
for j in i:
    rows.append(dict(pair=j,split='cal' if j<256 else 'test',A_offset=offsets[0,j],B_offset=offsets[1,j],A_tick0=int(out['AHc'][j]),B_tick0=int(out['BHc'][j]),first_sign=order[j]))
save('pairs',rows)
np.savez_compressed('prepared.npz',**out)
