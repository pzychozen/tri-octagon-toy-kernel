"""Checks against the archived January and March sources and Research 032.
From TriOcta_Lab, use python -B tests/seed_checks.py in the torment environment.
"""
import csv,hashlib,sys,zipfile
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist,squareform
LAB=Path(__file__).resolve().parents[1]
BOOK=LAB.parent/'038_SRG_Operators_and_Seeds'
sys.path.insert(0,str(LAB))
import seed_lab as lab

def records(path):
    with path.open(encoding='utf-8-sig') as f:
        return list(csv.DictReader(f))

def original(name,hash_,raw=None,excerpt=None):
    if raw is None:raw=(BOOK/'originals'/name).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=hash_:
        raise ValueError('Changed historical input '+name)
    code=raw.decode('utf-8-sig')
    if excerpt:code='\n'.join(code.splitlines()[excerpt])
    env=dict(np=np,pdist=pdist,squareform=squareform,__name__='archived')
    exec(compile(code,name,'exec'),env)
    return env

def historical():
    ref=original('refu.py','923b797dc79fc36951c9a39a4fe8fbd825416f5ccbbb624524ed2fc021dc282a')
    t=original('tgmo(1).py','08e44adecc7b0c03d1c96beac21c45f5022130074381ab69df2348feeee95d79')
    grid=lab.grid({})
    snapshots={f['at']:f['fields'] for f in grid['frames']}
    assert len(grid['rows'])==101 and 100 in snapshots
    for j,mode in enumerate(['paper','signed']):
        x=np.random.RandomState(0).randn(64,64)
        for k in range(100):
            x,_=ref['refu_step'](x,k*.05,.05,.5,Hmax=ref['compute_Hmax'](0,5),
                 tgmo_fn=lambda a:t['toroidal_laplacian'](a,1,.6),
                 D_fn=lambda a,_:a,nonlinear_fn=lambda a:.1*np.tanh(a),
                 rpco_mode=mode,rpco_L=10,rpco_eps=1e-6)
            np.testing.assert_allclose([x.mean(),x.std()],grid['rows'][k+1][3+j*8:5+j*8],atol=2e-11,rtol=2e-11)
            if k+1 in snapshots:
                np.testing.assert_allclose(x.ravel(),snapshots[k+1][j],atol=2e-11,rtol=2e-11)
    y=lab.grid(dict(start='triad',k=0,lam=0))
    v=np.array([-.5,0,2.])
    np.testing.assert_allclose(np.array(y['first']).reshape(3,3)[:,0],v+.05*(np.ones((3,3))-3*np.eye(3))@v)
    print('January fields and 3-site reduction OK')
    with zipfile.ZipFile(BOOK/'originals/simulations.zip') as f:
        name=next(s for s in f.namelist() if s.endswith('srg_golden_tower_II.py'))
        tower=original(name,'147a32be3b6d6aad17ada6ab7be2fbc3994c3363f74d6a2b351fb8eecda80304',
                       f.read(name),slice(30,254))
    src=tower['GoldenTowerFieldII'](80,4,seed=2038,coupling_width=2.,breathing=True,
                              breathing_epsilon=1.,nonlinear_strength=.001)
    src.evolve(600)
    expected=np.array([[l['mean_R'],l['L'],m['R_mean'],*[b['bands'][j]['mean_R'] for j in range(4)]]
              for l,m,b in zip(src.L_history,src.metrics_history,src.band_history)])
    actual=np.array(lab.tower({})['rows'])[:,[1,2,3,8,9,10,11]]
    print('Tower II, max absolute difference',abs(actual-expected).max())
    np.testing.assert_allclose(actual,expected,atol=1e-11,rtol=1e-11)
    assert np.max(lab.tower(dict(breathing=0))['spectra'][0])==0

def memory():
    s=lab.seeds(dict(layout='original',gate=300),False)
    ref=np.loadtxt(BOOK/'triple.csv',delimiter=',',skiprows=1)
    a=np.array(s['rows'])[1:]
    actual=a[:,[16,1,2,3]]
    print('March triple, max absolute difference',abs(actual-ref[:,1:]).max())
    np.testing.assert_allclose(actual,ref[:,1:],atol=1e-12,rtol=1e-12)
    assert a[:,9].sum()==0
    for p in (dict(exchange=0),dict(gate=0)):
        s=lab.seeds(p,False)
        np.testing.assert_array_equal(s['final'],s['control'])
        assert s['rows'][-1][13]==s['rows'][-1][18]==0
    s=lab.seeds(dict(gate=1))
    assert np.all(np.array(s['frames'][1]['flow'])[~np.eye(3,dtype=bool)]>0)
    a=np.array(s['rows'])
    assert a[1,12]>0 and np.all(a[2:,12]==0) and a[-1,15]>0
    assert np.all(a[1:,18]==a[1,9])
    assert sum(s['frames'][-1]['received'])==a[1,9]
    np.testing.assert_allclose(np.mean(s['frames'][-1]['foreign']),a[-1,14])
    assert len(lab.query({'view':'controls'})['placements'])==72
    for field in ('exchange','placements','origin_control'):
        rows=records(LAB/'data'/(field+'.csv'))
        assert len(rows)==(96 if field=='exchange' else 72)
        if field=='placements':
            assert all(float(v['total_transfer'])>0 and float(v['active_edges'])>107000 for v in rows)
            np.testing.assert_allclose([np.mean([float(v[key]) for v in rows]) for key in ('final','frozen','blocked')],
                         [.37962963,.37847222,.55277778])
            assert [sum(int(v[k]) for v in rows) for k in ('received_test','received_correct',
                         'majority_test','majority_correct')]==[4308,1635,2942,952]
    order=records(LAB/'data/group_order.csv')
    assert len(order)==72 and sum(v['initial_order']==v['direct_order'] for v in order)==45
    print('Exchange and paired controls OK')

def axis():
    d=lab.axis({})
    a=np.array(d['rows'])
    ref=np.genfromtxt(LAB.parent/'032_Plasticity_and_Stability'/'seed24_probe.csv',delimiter=',',names=True)
    np.testing.assert_allclose(a[:,1],ref['v'][1:],atol=1e-11)
    np.testing.assert_allclose(a[:,6:9],np.column_stack([ref[k][1:] for k in ['I1','I2','I3']]),atol=1e-11)
    assert a[a[:,1]>=.8][-1,0]==1006
    z=np.array(d['omega'])
    v=z[:-1,:,0]+1j*z[:-1,:,1]
    center=v.mean(1,keepdims=True)
    predicted=-4*(center.conj()*(v-center)).real/(abs(v)**2).sum(1,keepdims=True)
    np.testing.assert_allclose(a[:,12:15]-a[:,3:6],predicted,atol=1e-14)
    rows=records(LAB/'data/axis_study.csv')
    recorded={r['seed']:r for r in records(LAB.parent/'032_Plasticity_and_Stability'/'matched_replay_06668.csv')
              if float(r['eps'])==.0002 and float(r['g'])==.6668}
    assert len(recorded)==400
    for v in rows:
        r=recorded[v['seed']]
        assert abs(float(r['tv_lag1'])-float(v['full_one']))<1e-12
        assert (int(r['last08'])<=1270)==(float(v['velocity'])<.8)
    sub=[v for v in rows if float(v['velocity'])<.8]
    assert len(rows)==400 and len(sub)==121
    assert max(float(v['no_graph_one']) for v in sub)<.000601<.155<min(float(v['full_one']) for v in sub)
    assert max(float(v['half_turn_two']) for v in rows)<1e-14
    print('Research 032 replay, half-turn identity and 400-seed table OK')

def fingerprints():
    for k,sign in [('positive',1),('negative',-1)]:
        angles=np.array(lab.query(dict(view='fingerprint',channel=k))['angles'])
        h=np.mean(np.exp(3j*angles),axis=-1)
        np.testing.assert_allclose(h[:,1],np.exp(sign*1j*np.deg2rad(96.48))*h[:,0],atol=1e-13)
    for k in ('gravity','free'):
        assert np.shape(lab.query(dict(view='fingerprint',channel=k))['angles'])==(772,3)
    print('Harmonic rotation and January window OK')

if __name__=='__main__':
    fingerprints()
    axis()
    memory()
    historical()
