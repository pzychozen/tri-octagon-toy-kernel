"""Read the Jan 27 output rows without rerunning or editing the simulator."""
from pathlib import Path
import csv, json, hashlib, math
from collections import Counter, defaultdict
import numpy as np
from scipy.stats import binomtest
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SRC=ROOT/'kernel_TO'
RUN='rgdconn_20260127_124028_f1c8591b5410'
def src(kind):
    return SRC/'outputs'/(RUN+'_'+kind)
def save(name,rows):
    with (HERE/name).open('w',newline='',encoding='utf8') as out:
        w=csv.DictWriter(out,fieldnames=rows[0].keys())
        w.writeheader();w.writerows(rows)
def data():
    with src('rows.csv').open(encoding='utf-8-sig',newline='') as f:
        yield from csv.DictReader(f)
def summary(pairs):
    n=len(pairs)
    if not n:return dict(n=0,J_first=0,ties=0,Z_first=0,p_Z_first=None,mean_J=None,mean_Z=None,mean_delay=None)
    x=np.asarray(pairs)
    d=x[:,0]-x[:,1]
    return dict(n=n,J_first=int(sum(d<0)),ties=int(sum(d==0)),Z_first=int(sum(d>0)),p_Z_first=float(np.mean(d>0)),
                mean_J=np.mean(x[:,0]),mean_Z=np.mean(x[:,1]),mean_delay=np.mean(d))
def cp(k,n):
    return tuple(binomtest(k,n).proportion_ci(.95,method='exact'))
def main():
    meta=json.loads(src('meta.json').read_text())
    points=defaultdict(list)
    allpairs=[]
    counts=Counter();flags=Counter();byk=defaultdict(list)
    for r in data():
        i=int(r['point_index'])
        j,z=float(r['tJ_settle']),float(r['tZ_settle'])
        stable=r['is_stable']=='True'
        fj,fz=map(math.isfinite,(j,z))
        assert stable==(r['fail_reason']=='ok')
        assert int(r['T'])==300 and float(r['dt'])==.05
        counts[stable,fj,fz]+=1;flags[r['fail_reason']]+=1
        points[i].append((r,stable,fj,fz,j,z))
        if stable and fj and fz:
            allpairs.append((j,z));byk[float(r['k3_scale'])].append((j,z))
    assert len(points)==meta['n_points']==1089
    cells=[]
    with src('postagg.csv').open(encoding='utf-8-sig',newline='') as f:
        post={int(r['point_index']):r for r in csv.DictReader(f)}
    for i,a in sorted(points.items()):
        assert sorted(int(t[0]['seed']) for t in a)==list(range(1,33))
        pars={tuple(map(float,(r['eps'],r['g'],r['k3_scale']))) for r,*_ in a}
        assert len(pars)==1
        e,g,k=pars.pop()
        info=summary([(j,z) for _,ok,fj,fz,j,z in a if ok and fj and fz])
        nf,nj,nz=[sum(c) for c in list(zip(*a))[1:4]]
        lo,hi=cp(info['Z_first'],info['n']) if info['n'] else (None,None)
        row=dict(point=i,eps=e,g=g,k3_scale=k,finite=nf,tJ_defined=nj,tZ_defined=nz,**info,
                 cp95_min=lo,cp95_max=hi,postagg_n=int(post[i]['n_settle_pairs']))
        cells.append(row)
    save('cells.csv',cells)
    save('by_scale.csv',[dict(k3_scale=k,**summary(v)) for k,v in sorted(byk.items())])
    print('Source F, J defined, Z defined',counts,flags)
    print('Finite seeds per cell',Counter(t['finite'] for t in cells))
    print('With both times',summary(allpairs))
    print('Cells',len(cells),'J finite mismatch',sum(t['finite']!=t['tJ_defined'] for t in cells),
          'Z finite mismatch',sum(t['finite']!=t['tZ_defined'] for t in cells),
          'postagg n mismatch',sum(t['n']!=t['postagg_n'] for t in cells))
    valid=[t for t in cells if t['n']]
    print('Paired cells',len(valid),'delay signs', Counter(np.sign(t['mean_delay']) for t in valid))
    print('Cells Z-first prob vs 0.5',Counter(np.sign(t['p_Z_first']-.5) for t in valid))
    print('Cells with any ties',sum(bool(t['ties']) for t in valid),
          'sign/majority disagreement',sum((t['p_Z_first']<.5)!=(t['mean_delay']<0) for t in valid))
    print('Z times',Counter(round(z,2) for j,z in allpairs).most_common(8))
    print('Pair counts by k3')
    for k,v in sorted(byk.items()):
        s=summary(v)
        print(k,*[round(float(s[y]),4) for y in ('n','J_first','ties','Z_first','mean_delay','mean_J','mean_Z')])
    print('Proportion intervals',cp(0,8),cp(1,8),cp(0,32))
    print('Largest positive delay',max(valid,key=lambda t:t['mean_delay']))
    print('Largest negative delay',min(valid,key=lambda t:t['mean_delay']))
    files=[src(s) for s in ['rows.csv','meta.json','postagg.csv']]+[SRC/n for n in ['rgd_connection_diagnostics.py','scan_rgd_connection.py','analyze_rgd_rows.py','model_core.py','definitions.py']]+list(HERE.glob('*.pdf'))
    save('sources.csv',[dict(path=p.relative_to(ROOT).as_posix(),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in files])
if __name__=='__main__':main()
