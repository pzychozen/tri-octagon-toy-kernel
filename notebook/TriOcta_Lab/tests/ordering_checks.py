"""Check the packaged readouts against notebook 036 and a saved Lab recording."""
import csv
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import numpy as np
from scipy.stats import binomtest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import ordering as od

def table(file):
    with (ROOT.parent/'036_Temporal_Ordering'/file).open(newline='',encoding='utf8') as stream:
        yield from csv.DictReader(stream)

def run(**cfg):
    return od.query(ROOT/'runs',dict(source='control',**cfg))

def index(r):
    return (.1,.15,.2).index(float(r['g']))*24+(.8,1.,1.2).index(float(r['k3_scale']))*8+int(r['seed'])-1

def matches(a,r,columns):
    for name,k in columns.items():
        i=a[k]['event']
        expected=round(float(r[name])/.05) if r[name] else None
        assert i==expected,(r,name,i,expected)
        assert (a[k]['confirm'] is None)==(expected is None)

def controls():
    base=run(cohort=True)
    turn=run(cohort=True,angle=90)
    assert base['settings']['n']==300 and len(base['cohort'])==72
    assert turn['signals']['J']==base['signals']['real']
    assert base['signals']['J']==base['signals']['imag']
    for k in 'CMZ':
        assert base['signals'][k]==turn['signals'][k]
    changed=0
    for r in table('components.csv'):
        i=index(r)
        a=base['cohort'][i]['v5']
        matches(a,r,dict(chiral='C',J='J',macro='M',total='Z'))
        assert a['J']['cut']==float(r['v5_cut_J'])
        assert a['C']['event']<a['J']['event'] and a['Z']['event']==a['M']['event']
        changed+=a['J']['event']!=turn['cohort'][i]['v5']['J']['event']
    assert changed==69
    methods={'v5':'v5','v5_quarter_turn_J':'v5','v5_centered_variance':'centered',
             'trailing_1e-08_hold':'hold','trailing_1e-08_suffix':'suffix'}
    pairs=0
    for r in table('local_pairs.csv'):
        if r['method'] not in methods:continue
        data=turn if r['method']=='v5_quarter_turn_J' else base
        matches(data['cohort'][index(r)][methods[r['method']]],r,dict(J='J',comparison='Z'))
        pairs+=1
    assert pairs==360
    for r in table('length_pairs.csv'):
        n=int(r['n_samples'])
        for cfg,prefix in [({},''), (dict(pinned=True,window=30,hold=7,tail=60),'fixed_')]:
            a=run(n=n,control=index(r),**cfg)
            matches(a['results']['v5'],r,{prefix+'J':'J',prefix+'total':'Z'})
    for r in table('split200_pairs.csv'):
        a=run(n=200,control=index(r),pinned=True,window=int(r['w']),hold=int(r['hold']),tail=int(r['tail']))
        matches(a['results']['v5'],r,dict(J='J',total='Z'))
    print('All 72 components, 360 detector/turn pairs, 8 horizons and 4 reversal settings match notebook 036.')

def archive():
    cells=od.atlas()['cells']
    assert len(cells)==1089
    sums=np.zeros(5,dtype=int)
    excluded=0
    for c in cells:
        seeds=c['seeds']
        assert [r[0] for r in seeds]==list(range(1,33))
        pairs=[j-z for _,ok,j,z,_ in seeds if ok and j is not None and z is not None]
        excluded+=sum(not ok and j is not None and z is not None for _,ok,j,z,_ in seeds)
        nonfinite=sum(not r[1] for r in seeds)
        assert len(pairs)==c['n'] and nonfinite==32-c['finite']
        values=np.asarray(pairs)
        counts=[int((values<0).sum()),int((values==0).sum()),int((values>0).sum())]
        assert counts==[c['J_first'],c['ties'],c['Z_first']]
        sums+=counts+[32-nonfinite-len(pairs),nonfinite]
        if pairs:
            assert np.isclose(np.mean(pairs),c['mean_delay'])
            assert counts[2]/len(pairs)==c['p_Z_first']
            ci=binomtest(counts[2],len(pairs)).proportion_ci(.95,method='exact')
            assert np.allclose(ci,[c['cp95_min'],c['cp95_max']])
        else:
            assert all(c[k] is None for k in ('mean_delay','p_Z_first','cp95_min','cp95_max'))
    assert sums.tolist()==[27660,135,81,20,6952] and excluded==11
    print('Archive counts, exclusions, means and intervals match in all 1,089 cells.')

def edges():
    assert od.first(np.array([1.,.5,.5]),2,1,False)==1
    assert od.first(np.array([2.,1.,1.]),2,1,True) is None
    assert od.first(np.array([0.,1.,0.]),None,1,False)==2
    for mode in od.METHODS:
        a=run(n=12,pinned=True,window=30,tail=60,hold=7,method=mode)
        assert a['results'][mode]['J']['reason']=='short'
        assert a['curves']['J']==[None]*12
        assert a['results'][mode]['delay'] is None
        r=run(method=mode)['results'][mode]['J']
        assert r['confirm']==(r['event']+6 if mode=='hold' else 299)
    for cfg in [dict(n=601),dict(n=-1),dict(angle=181),dict(delta=0),dict(control=72),dict(method='bad')]:
        try:run(**cfg)
        except ValueError:continue
        raise AssertionError(cfg)
    values=np.ones(30)*1e250
    out,_=od.detect(values,od.settings({},30))
    assert out['v5']['reason']=='overflow'
    print('Short inputs, missing estimates, strict thresholds and confirmation steps passed.')

def recording():
    name='20261224-075609-de3726'
    path=ROOT/'runs'/name
    archive=path/'history.npz'
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    data=od.query(ROOT/'runs',dict(source=name,angle=37))
    assert 'cohort' not in data and data['settings']['n']==5000
    with np.load(archive,allow_pickle=False) as h:
        s=data['signals']
        z=h['Omega']*np.exp(1j*np.deg2rad(37))
        np.testing.assert_allclose(s['J'],(z[:,0]*z[:,1].conj()*z[:,2]).imag,atol=1e-12)
        for k,raw,scale in [('C','Z_chiral','z_beta'),('M','Z_macro','z_alpha'),('Z','Z_vec',None)]:
            weight=abs(data['meta'][scale]) if scale else 1
            np.testing.assert_array_equal(s[k],weight*np.linalg.norm(h[raw],axis=1))
        with tempfile.TemporaryDirectory() as temp:
            folder=Path(temp)/name
            folder.mkdir()
            for f in ['config.json','status.txt']:(folder/f).write_bytes((path/f).read_bytes())
            fields={k:h[k][:100].copy() for k in ('Omega','t','Z_chiral','Z_macro','Z_vec','kappa')}
            fields['Omega'][51,0]=np.nan
            np.savez(folder/'history.npz',**fields)
            result=od.query(Path(temp),dict(source=name))
            assert result['meta']['available']==result['settings']['n']==51
            json.dumps(result,allow_nan=False)
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==digest
    print('Full Observatory readouts, finite prefix and unchanged recording hash passed.')

if __name__=='__main__':
    controls()
    archive()
    edges()
    recording()
