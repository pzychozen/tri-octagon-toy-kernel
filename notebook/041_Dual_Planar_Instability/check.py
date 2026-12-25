"""Audit exported checkpoints only. Run in Command Prompt after conda activate torment."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import numpy as np
import pandas as pd

here = Path(__file__).resolve().parent
source = here/'analysis'
ref = here.parents[2]/'trioctagon-physics/research_files/sources/Zenodo_research/18973061'
def read(file):
    return pd.read_csv(source/file, float_precision='round_trip')

def check_sources():
    manifest = []
    for path in sorted((here/'originals').iterdir()):
        data = path.read_bytes()
        assert data == (ref/path.name).read_bytes()
        manifest.append(dict(name=path.name, size=len(data), sha256=sha256(data).hexdigest(), local_copy=18973061))
    pd.DataFrame(manifest).to_csv(here/'sources.csv', index=False)
    with ZipFile(here/'originals/analysis.zip') as archive:
        for member in archive.infolist():
            if not member.is_dir():
                assert (source/member.filename).read_bytes() == archive.read(member)

def crossings(a, f):
    hits = []
    for q in [.1, .5, .9]:
        ii = np.flatnonzero(f >= q)
        if not len(ii):
            hits.append(np.nan)
            continue
        i = ii[0]
        assert i and f[i] > f[i-1]
        hits.append(a[i-1] + (q-f[i-1])*(a[i]-a[i-1])/(f[i]-f[i-1]))
    return hits + [hits[-1]-hits[0]]

def assess(d):
    assert len(d)==2400 and not d.duplicated(['deg','alpha','seed']).any()
    assert set(d.seed)==set(range(1,101)) and not d.missing_flag.any()
    assert np.allclose(d.theta, np.radians(d.deg))
    missing = set(d.columns[d.isna().any()])
    assert missing=={f'top{k}_{t}_100' for k in [1,2,3] for t in ['k','power']}
    assert d[list(missing)].isna().all().all()
    bad = d[d.E_tr_100 <= 0]
    assert len(bad)==1 and tuple(bad[['deg','alpha','seed']].values[0])==(0,.23,26)
    assert (d[['E_tr_0','E_tr_50']]>0).all().all()
    good = d[d.E_tr_100 > 0]
    np.testing.assert_allclose(np.log10(good.E_tr_100),good.logEtr100)
    # This simple decision tree reproduces the labels. The generating code is unknown.
    labels = np.select([d.Tr_rms_100>=1e4, d.E_tr_100>=1e3], ['runaway','amplified'], 'stable')
    assert np.all(labels==d.regime)
    d['K0'] = d.E_tr_0 / d.alpha**2
    d['K100'] = d.E_tr_100.where(d.E_tr_100>0) / d.alpha**2
    for t in [50,100]:
        e = d[f'E_tr_{t}']
        d[f'Q{t}'] = e.where(e>0)/(d.E_tr_0*(t/.0002)**2)
    d['late_gain'] = d.Q100/d.Q50
    original = read('summary_grouped.csv').set_index(['theta','alpha'])
    assert len(original)==24
    results = []
    for (deg,a), h in d.groupby(['deg','alpha']):
        row = original.loc[h.theta.iloc[0],a]
        assert len(h)==row.n==100 and row.frac_missing==0
        counts = {label:int((h.regime==label).sum()) for label in ['stable','amplified','runaway']}
        for key,n in counts.items():
            assert abs(n/100-row['frac_'+key]) < 1e-12
        for key,col in [('logEtr100','logEtr100'),('Tr100','Tr_rms_100'),('CTTmax100','CTT_max_100')]:
            np.testing.assert_allclose(np.quantile(h[col],[.1,.5,.9]),
                [row[key+'_'+q] for q in ('q10','med','q90')],rtol=1e-12)
        clean = h[h.E_tr_100>0]
        results.append(dict(deg=deg, alpha=a, projected_alpha=a*np.cos(np.deg2rad(deg)) if deg!=90 else 0,
            **counts, positive_E100=len(clean), raw_log_med=row.logEtr100_med,
            clean_log_med=np.log10(clean.E_tr_100).median(), Q50_min=h.Q50.min(),Q50_max=h.Q50.max(),
            Q50_med=h.Q50.median(), Q100_med=h.Q100.median(), late_med=h.late_gain.median(),
            late_q10=h.late_gain.quantile(.1),late_q90=h.late_gain.quantile(.9)))
    summary = pd.DataFrame(results)
    summary.to_csv(here/'cells.csv',index=False)
    thresholds = []
    for name in ['runaway','amplified_or_runaway']:
        old = read('alpha_c_'+name+'.csv').set_index('theta')
        for deg,h in summary.groupby('deg'):
            f = (h.runaway if name=='runaway' else 100-h.stable).to_numpy()/100
            a = h.alpha.to_numpy()
            v = crossings(a,f)
            r = old.loc[np.deg2rad(deg)]
            np.testing.assert_allclose(v, [r.alpha_10,r.alpha_50,r.alpha_90,r.transition_width_10_90],equal_nan=True)
            ids = np.flatnonzero(f>=.5)
            lo,hi = (a[ids[0]-1],a[ids[0]]) if len(ids) else (np.nan,np.nan)
            thresholds.append(dict(event=name,deg=deg,bracket_low=lo,bracket_high=hi,
                alpha10=v[0],alpha50=v[1],alpha90=v[2],width=v[3],alpha50_cos=v[1]*np.cos(np.deg2rad(deg)) if deg!=90 else v[1]*0))
    pd.DataFrame(thresholds).to_csv(here/'thresholds.csv',index=False)
    print('Labels', d.regime.value_counts().to_dict())
    print('Last aligned log median',summary.iloc[7].raw_log_med,summary.iloc[7].clean_log_med)
    print('Max |Q50-1|',abs(d.Q50-1).max())
    print('Per angle and seed relative K0 range',d.groupby(['deg','seed']).K0.agg(lambda v:np.ptp(v)/v.mean()).max())
    o=d[d.deg==90]
    print('Orthogonal K100 range',o.K100.min(),o.K100.max())
    print('Orthogonal late gain',o.late_gain.min(),o.late_gain.max())
    print('Orthogonal label crossing if E=1000',np.sqrt(1000/o.K100.median()))
    print('E / Tr² range', (good.E_tr_100/good.Tr_rms_100**2).agg(['min','max']).to_dict())

def compare(x,y):
    # Rank matching uses all 100, with no paired calibration.
    assert len(x)==len(y)==100 and len(np.unique(x))==len(np.unique(y))==100
    rx=np.argsort(x).argsort()+1
    ry=np.argsort(y).argsort()+1
    n=int((rx==ry).sum())
    # Separate experiment. Use 20 known pairs for a multiplicative correction,
    # then identify 80 queries by their nearest individual calibrated log value.
    def nearest(logx,logy):
        train=np.arange(1,101)%5==0
        k=np.median((logy-logx)[train])
        guess=logx[~train]+k
        dist=abs(logy[~train,None]-guess[None,:])
        wins=dist==dist.min(axis=1,keepdims=True)
        return (np.diag(wins)/wins.sum(axis=1)).sum()
    scores=[nearest(np.log10(x),np.log10(y))]
    for digits in [4,3]:
        a,b=(np.array([float(format(v,f'.{digits}g')) for v in arr]) for arr in [x,y])
        scores.append(nearest(np.log10(a),np.log10(b)))
    return dict(rank_matches=n,spearman=np.corrcoef(rx,ry)[0,1],median_ratio=np.median(y/x),
                calibrated80=scores[0],sig4_80=scores[1],sig3_80=scores[2]),rx,ry

def repeat(d):
    # Pairing check under random calibration splits and independent query permutations.
    rng=np.random.default_rng(41)
    rows=[]
    h=d[(d.deg==45)&(d.alpha==.2)].sort_values('seed')
    splits=[(rng.permutation(100),rng.permutation(80)) for _ in range(1000)]
    for field in ['E_tr','SpecPeak_tr']:
        for digits in [None,4,3]:
            x,y=(h[field+'_'+t].to_numpy() for t in ('50','100'))
            if digits:
                x,y=(np.array([float(format(v,f'.{digits}g')) for v in a]) for a in (x,y))
            a,b=np.log10(x),np.log10(y)
            hits,control=[],[]
            for idx,shuffled in splits:
                cal,test=idx[:20],idx[20:]
                offset=np.median(b[cal]-a[cal])
                dist=abs(b[test,None]-(a[test][None,:]+offset))
                tied=dist==dist.min(axis=1,keepdims=True)
                score=tied/tied.sum(axis=1,keepdims=True)
                hits.append(score.trace())
                control.append(score[shuffled].trace())
            rows.append(dict(field=field,digits=digits or 'full',splits=len(splits),candidates=80,
                min_correct=min(hits),max_correct=max(hits),mean_correct=np.mean(hits),
                median_correct=np.median(hits),mean_shuffled=np.mean(control)))
    pd.DataFrame(rows).to_csv(here/'split_checks.csv',index=False)

def ranks(d):
    mixed=d[d.deg==45]
    records=[]
    dots=pd.DataFrame({'seed':np.arange(1,101)})
    for a,h in mixed.groupby('alpha'):
        ordered=h.sort_values('seed')
        for tag in ['E_tr','SpecPeak_tr','Tr_rms','CTT_max','H_tr']:
            x,y=(ordered[tag+'_'+t].to_numpy() for t in ('50','100'))
            obs,rx,ry=compare(x,y)
            records.append(dict(alpha=a,field=tag,**obs))
            if a==.20:
                dots[tag+'_50_rank']=rx
                dots[tag+'_100_rank']=ry
    dots.to_csv(here/'mixed_020_ranks.csv',index=False)
    result=pd.DataFrame(records)
    result.to_csv(here/'time_pairs.csv',index=False)
    print(result[result.field.isin(['SpecPeak_tr','E_tr'])].to_string(index=False))
    across=[]
    for deg,tag in [(45,'SpecPeak_tr_100'),(45,'E_tr_100'),(90,'CTT_max_100')]:
        w=d[d.deg==deg].pivot(index='seed',columns='alpha',values=tag)
        for a in w.columns:
            for b in w.columns[w.columns>a]:
                x,y=w[a].to_numpy(),w[b].to_numpy()
                obs,_,_=compare(x,y)
                across.append(dict(deg=deg,field=tag,alpha_low=a,alpha_high=b,
                    relative_spread=np.ptp(y/x)/np.median(y/x),max_abs_shift=max(abs(x-y)),**obs))
        if deg==90:
            print('90° smallest CTTmax gap at .02',min(np.diff(np.sort(w[.02]))))
            at50=d[(d.deg==90)&(d.alpha==.02)].sort_values('seed').CTT_max_50.to_numpy()
            print('90° CTTmax time control',compare(at50,w[.02].to_numpy())[0])
    cross=pd.DataFrame(across)
    cross.to_csv(here/'coupling_pairs.csv',index=False)
    print(cross[(cross.alpha_low==.11)&(cross.alpha_high==.2)].to_string(index=False))
    print('Orthogonal max shift',cross[cross.deg==90].max_abs_shift.max())
    print('Orthogonal same rank',cross[cross.deg==90].rank_matches.min())

if __name__=='__main__':
    check_sources()
    d=read('summary_per_run.csv')
    d['deg']=np.rint(np.rad2deg(d.theta)).astype(int)
    assess(d)
    ranks(d)
    repeat(d)
