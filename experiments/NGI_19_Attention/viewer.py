"""Create an offline viewer from recorded results, with consistency checks."""
import csv
import json
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
def rows(name):
    with (root/(name+'.csv')).open(encoding='utf-8') as f:
        yield from csv.DictReader(f)
def sum_into(data,key,row,fields):
    box=data.setdefault(key,{k:0 for k in fields})
    for k in fields:
        box[k]+=int(row[k])
data={'routes':{},'angle':{},'alarms':{},'slots':list(rows('sentinel/seed8166'))}
fields='checks launches hits found falseAlarms own netOwn netContact netForeign gains losses due'.split()
for r in rows('revisit'):
    if int(r['seed'])<10100 or r['rule']!='align':
        continue
    for k in ('both',r['seed'][:2]):
        sum_into(data['routes'],'-'.join([k,r['origin'],r['delay'],r['mode']]),r,fields)
for r in rows('rotate'):
    sum_into(data['angle'],r['angle'],r,'checks tries netOwn netForeign lowerA lowerB lowerC upperA upperB upperC'.split())
for r in rows('sentinel/spring'):
    if r['scenario']=='burst' and r['background']=='empty' and r['clock']=='upper':
        data['alarms'][r['arm']+r['sigma']]=r
assert data['routes']['both-30-15-quietJoint']['netOwn']==116
assert data['routes']['both-30-15-joint']['netOwn']==-351
assert data['angle']['120']['lowerB']==55
assert data['alarms']['keyed1e-9']['alarms']=='1547'
assert len(data['slots'])==14
data['reads']={}
for r in rows('holdout'):
    if int(r['seed'])>=14100:
        sum_into(data['reads'], r['scope']+'-'+r['source'],r,'n relative bearing parity r_b r_p all'.split())
assert data['reads']['all-neighbor']['all']==2846
assert data['reads']['probe-own']['all']==81
page=(root/'template.html').read_text(encoding='utf8').replace('/*EVIDENCE*/null',json.dumps(data,separators=(',',':')))
target=root/'Listen.html'
if '--write' in sys.argv:
    target.write_text(page,encoding='utf-8',newline='\n')
else:
    assert target.read_text(encoding='utf-8')==page
print('Checked the recorded viewer data')
