"""Pack 044 tables and original lock counts for the offline browser observer."""
from pathlib import Path
from zipfile import ZipFile
import csv,io,json,re
import numpy as np

lab=Path(__file__).resolve().parents[1]
src=lab.parent/'044_Cylindrical_Harmonics'
def read(path):
    with (src/path).open(encoding='utf8') as f:return list(csv.DictReader(f))

def start(seed):
    rng=np.random.default_rng(seed)
    return [rng.normal(scale=s,size=(3,2)).tolist() for s in (.5,.1)]

result=dict(starts=[start(i) for i in range(400)],blocks=[],heights=[])
peaks=read('compatible_targets.csv')
with ZipFile(src/'originals'/'geometry_coupling_test_v2_fixed.zip') as z:
    for f in sorted(z.namelist()):
        if not f.endswith('trinity_per_seed.csv'):continue
        h,n,mode,start_seed=re.search(r'_h0(\d+)_n(\d+)_(\w+?)_s(\d+)_',f).groups()
        h,n,s=int(h)/100,int(n),int(start_seed)
        target,=[r for r in peaks if (float(r['height']),int(r['n']),r['mode'],int(r['first_seed']))==(h,n,mode,s)]
        trials=list(csv.DictReader(io.StringIO(z.read(f).decode('utf-8-sig'))))
        lam=sorted(set(float(r['lambda_g']) for r in trials))
        if 'couplings' in result:assert result['couplings']==lam
        result['couplings']=lam
        counts=np.full((200,14),-1)
        for row in trials:
            v=float(row['lock_frac'])*2400
            assert abs(v-round(v))<1e-9
            counts[int(row['seed'])-s,lam.index(float(row['lambda_g']))]=round(v)
        assert counts.min()>=0 and counts.max()<=2400
        result['blocks'].append(dict(height=h,n=n,mode=mode,first=s,source=f,
            targets=list(map(float,target['peaks_deg'].split())),counts=counts.tolist()))
    f,=[p for p in z.namelist() if p.endswith('100524/results.csv')]
    for row in csv.DictReader(io.StringIO(z.read(f).decode('utf-8-sig'))):
        def value(k):
            x=float(row[k])
            return x if np.isfinite(x) else None
        result['heights'].append(dict(shape=row['shape'],h=round(value('height'),2),turn=value('rot_deg'),
            A4=value('A4'),gain=value('ring_mean_mean'),solver=row['solver'],
            modes=[dict(m=m,mag=value(f'R{m}_mag'),phase=value(f'R{m}_phase_deg')) for m in range(1,13)]))
assert len(result['blocks'])==40 and len(result['heights'])==51
(lab/'web'/'harmonics-data.json').write_text(json.dumps(result,separators=(',',':'),allow_nan=False),encoding='utf8')
print('40 blocks, 112000 fractions, 400 starts, 51 field rows')
