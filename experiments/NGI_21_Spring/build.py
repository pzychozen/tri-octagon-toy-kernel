"""Bundle the recorded NGI 21 experiments as an offline page or local Lab observer."""
from pathlib import Path
import csv, json, sys
here=Path(__file__).resolve().parent
book=here.parent/'NGI_PAPER_BY_PAPER_20261224_01'
if not book.exists():
    book=here.parents[1]/'notebook'
web=book/'TriOcta_Lab/web'
def read(p):
    return p.read_text(encoding='utf8')
def rows(name):
    return csv.DictReader(read(here/name).splitlines())
tape=json.loads(read(here/'seed24.json'))
letters={int(r['t']):[r['lettersOnline'],r['lettersOffline']] for r in rows('origin/seed24.csv')}
assert len(tape['sensor'])==len(tape['grade'])==5000
assert set(letters)=={k for k,x in enumerate(tape['sensor']) if x}
data={'tape':tape,'letters':letters,'summary':[r for r in rows('summary.csv') if r['start']=='25100'],
      'pulses':list(rows('duration/pulse.csv')),'clocks':{}}
for kind in ('duration','slots'):
    r=next(r for r in rows('wire.csv') if r['seed']=='25100' and r['arm']=='normal' and r['loss']=='0' and r['kind']==kind)
    clock=data['clocks'][kind]={k:int(r[k]) for k in ['first','ack','answer']}
    clock['trace']=[r for r in rows('timeline.csv') if r['kind']==kind]
    assert len(clock['trace'])==clock['ack']+1 and clock['answer']==8
assert len(data['pulses'])==15 and len(data['summary'])==18
base=read(here.parent/'NGI_20_Mirrors/template.html').split('<style>')[1].split('</style>')[0]
html=read(here/'template.html').replace('/*BASE*/',base)
js='(function(){\n"use strict";\nconst data='+json.dumps(data,separators=(',',':'))+';\n'+read(here/'viewer.js')+'\n})();'
assert '</script' not in js.lower()
offline=html.replace('<script src="listening.js"></script>','<script>'+js+'</script>')
def export(file,s):
    if '--write' in sys.argv:
        file.write_text(s,encoding='utf8',newline='\n')
    else:
        assert read(file)==s,file
export(here/'Listening.html',offline)
if '--lab' in sys.argv:
    if (web/'recovery.html').exists():
        html=html.replace('</nav>','<a href="recovery.html" target="_blank" rel="noopener">Missing events ↗</a></nav>')
    export(web/'listening.html',html)
    export(web/'listening.js',js)
print('Checked',len(letters),'contacts and both spring exchanges. Offline HTML bytes',len(offline.encode()))
