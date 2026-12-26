"""Check event-level claims and paired totals from NGI 19. No private inputs."""
import csv
from pathlib import Path
from collections import Counter

def rows(name):
    with Path(__file__).resolve().parent.joinpath(name+'.csv').open(encoding='utf8',newline='') as f:
        yield from csv.DictReader(f)

def stat(data, keys):
    return tuple(sum(int(r[k]) for r in data) for k in keys.split())

runs = list(rows('revisit'))
def sample(mode, lo=10100, hi=12228, origin=30, delay=15):
    return [r for r in runs if r['mode']==mode and r['rule']=='align' and lo<=int(r['seed'])<hi
            and int(r['origin'])==origin and int(r['delay'])==delay]

for mode in ('none','joint','quiet','quietPole','quietFixed','quietSham','quietQ','quietJoint'):
    d=sample(mode)
    assert len(d)==len(set(r['seed'] for r in d))==256
    assert stat(d,'due')==(326395,)
    print(mode,stat(d,'allSent checks launches hits own netOwn netForeign missed netFlips'))
for a,b,plain,guard in [(10100,10228,-185,55),(12100,12228,-166,61)]:
    for mode,net in [('joint',plain),('quietJoint',guard)]:
        assert stat(sample(mode,a,b),'netOwn')==(net,)
for o,t,y in [(30,13,0),(30,17,2),(0,15,0)]:
    assert stat(sample('quietJoint',origin=o,delay=t),'netOwn')==(y,)
assert stat(sample('quietJoint',6164,6228),'launches netOwn')==(0,0)
assert stat(sample('quietQ'),'launches netOwn netForeign')==(134,116,48)
ledger=list(rows('wake-log'))
assert len(ledger)==130
assert stat(ledger,'ordinary sameGap success own foreign')==(0,0,122,116,48)
assert len({(r['seed'],int(r['t'])//12) for r in ledger})==130
for r in ledger:
    t=int(r['t'])
    assert t+15==int(r['arrival']) and t%12//2==t//12%6==int(r['slot'])
    assert min(int(r['miss']),int(r['gapAge']))>=8 and float(r['Q'])>=.99 and r['opposite']=='1'
    if int(r['own']):
        assert (r['source'],r['letter'],r['alternative'])==('0','0','1')
for row in sample('quietJoint'):
    local=[r for r in ledger if r['seed']==row['seed']]
    assert (len(local),*stat(local,'success own foreign'))==stat([row],'launches hits netOwn netForeign')
    assert row['netFlips']=='0'
assert sum(int(r['netOwn'])>0 for r in sample('quietJoint'))==23
print('Both signatures would pass',sum(int(r['own'])*int(r['foreign']) for r in ledger))
print('Legal matches',Counter(r['rule'] for r in rows('legal')))
for name in ('first','last','cue','cueOnly'):
    a=[r for r in rows('probes') if r['seed']!='24' and r['origin']=='30' and r['delay']=='15' and r['name']==name and r['complete']=='1' and r['rule']=='align']
    print('Full blocks',len(a),name,stat(a,'tries checks newOwn lostOwn newForeign netOwn netForeign'))
rr=[r for r in rows('routing') if r['seed']!='24' and r['origin']=='30' and r['delay']=='15']
for name in ('hold','always','reopen','verdict','local','align','opposed'):
    print(name,stat([r for r in rr if r['rule']==name],'own flips suffixUseful'))
for angle in [0,120,15,-15,30]:
    print('Bearing',angle,stat([r for r in rows('rotate') if int(r['angle'])==angle],'tries netOwn netForeign'))
for r in rows('sentinel/spring'):
    if r['clock']!='upper' or r['sigma']!='1e-9':
        continue
    if r['scenario']=='burst' and r['background']=='empty':
        assert stat([r],'runs possible requests')==(4704,2685,1547)
        if r['arm']=='keyed':
            assert stat([r],'missedBits spurious found wokeNoHit')==(0,0,1150,397)
        if r['arm'] in ('blocked','late'):
            assert stat([r],'missedBits found')==(1547,0)
    if r['scenario']=='only' and r['arm']=='keyed' and r['background']=='foreign':
        assert stat([r],'alarms falseRuns')==(349,98)
for name,expected in [('own',(76059,12944,12944)),('neighbor',(76059,40761,2846)),('offset47',(76059,34266,3719)),('own90',(76059,12944,0))]:
    h=[r for r in rows('holdout') if r['scope']=='all' and r['source']==name and int(r['seed'])>=14100]
    assert len(h)==128 and sum(int(r['n'])==0 for r in h)==4 and stat(h,'n relative all')==expected
print('NGI 19 checks passed')
