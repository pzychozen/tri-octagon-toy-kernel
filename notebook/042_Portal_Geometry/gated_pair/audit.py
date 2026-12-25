"""Check data integrity, counter isolation, copied source and report consistency."""
from model import *
import re
def table(name):
    with (DIR/(name+'.csv')).open() as f:return list(csv.DictReader(f))
def one(rows,**keys):
    rec,=[r for r in rows if all(str(v)==r[k] for k,v in keys.items())]
    return rec
assert schedule()[120] and not schedule()[7] and all(schedule()[k] for k in range(7))
for fn in ('README.md','METHODS.md'):
    for path in re.findall(r'\]\(([^#)]+)',(DIR/fn).read_text(encoding='utf8')):
        assert (DIR/path).is_file(),path
for name in ['scores','controls','local_scores','layout_scores','registration']:
    for r in table(name):
        right,tie,wrong=map(int,[r['right'],r['unresolved'],r['wrong']])
        assert right+tie+wrong==1024 and (right+tie/2)/1024==float(r['accuracy'])
local=table('local_scores')
def measure(key,msg,lag,what='standard',sd=0.):
    return one(local,condition=key,msg=msg,lag=lag,readout=what,noise_sd=sd)
with np.load('local_margins.npz') as m:
    for key in m.files:
        branch,msg,t,sd=key.split('_')
        x=m[key]*[-1,1]
        score=measure(branch,msg,t,sd=sd)
        assert (x>1e-12).sum()==int(score['right'])
        assert (abs(x)<=1e-12).sum()==int(score['unresolved'])
assert measure('HZ','phase',60)['right']=='926'
assert measure('HZ','phase',60)['unresolved']=='1'
assert measure('HZ','phase',128)['unresolved']=='1024'
assert measure('IZ','phase',60)['right']=='1021'
assert all(measure('ZZ','phase',t)['unresolved']=='1024' for t in LAGS)
assert float(measure('HZ','phase',60,'shuffle')['accuracy'])<.52
# Confirm fresh and initial test preparations differ, while all clock cells are represented.
with np.load('prepared.npz') as a,np.load('fresh.npz') as f:
    assert (a['offsets'][0]!=f['a']).all() and (a['offsets'][1]!=f['b']).all()
    assert np.array_equal(a['a'],f['ca']) and np.array_equal(a['b'],f['cb'])
    assert not a['BZm'].any() and not a['BIm'].any()
    assert np.bincount((4*a['a']+a['b'])[256:]).tolist()==[32]*16
with np.load('trials.npz') as r:
    assert r['HZ_phase'].shape==(7,768,3,11)
    assert not r['HZ_phase'][...,4].any()
    assert not r['IZ_phase'][...,4].any()
    # None of the live source, write inputs or any later opening is needed by free().
    q=load('B','Z')
    y=replay(q,r['HZ_phase_inputs'])
    assert np.array_equal(evolve(y),r['HZ_phase'])
    assert np.max(abs(r['source_Z_phase'][:,:,2]-r['source_Z_phase'][:,:,0]))<1e-14
    assert np.max(abs(r['ZZ_phase'][:,:,2]-r['ZZ_phase'][:,:,0]))<1e-12
for r in table('transplants'):
    if r['keep']=='reset':assert float(r['largest'])==0
for key,msg in [('H','phase'),('I','phase'),('Z','norm')]:
    p=table('precision')
    v=[float(one(p,A=key,msg=msg,lag=t,angle=.3)['phase']) for t in [60,256,4096]]
    assert abs(v[0]-v[-1])<1e-16 and abs(v[-1])>1e-12
assert json.loads((DIR/'044_control.json').read_text())['test'][2]['after']==.9453125
print('All files, paired counts, held-out scores, counter balance, replay, transplants and precision checks passed.')
