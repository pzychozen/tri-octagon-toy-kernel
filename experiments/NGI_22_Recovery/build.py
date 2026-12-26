"""Bundle the recorded NGI 22 experiments as an offline page or local Lab observer."""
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
examples=list(rows('examples.csv'))
data={'examples':examples,'tests':list(rows('tests.csv')),'model':list(rows('model.csv')),
      'tape':json.loads(read(here/'pilot/seed15100.json')),'pilot':next(rows('pilot/results.csv')),
      'times':sorted({int(r['t']) for r in examples})}
assert len(examples)==len(data['times'])*9 and data['pilot']['found']=='12279'
assert len(data['tests'])==18 and len(data['model'])==8
base=read(here.parent/'NGI_20_Mirrors/template.html').split('<style>')[1].split('</style>')[0]
html=read(here/'template.html').replace('/*BASE*/',base)
js='(function(){\n"use strict";\nconst data='+json.dumps(data,separators=(',',':'))+';\n'+read(here/'viewer.js')+'\n})();'
assert '</script' not in js.lower()
offline=html.replace('<script src="recovery.js"></script>','<script>'+js+'</script>')
def export(file,s):
    if '--write' in sys.argv:
        file.write_text(s,encoding='utf8',newline='\n')
    else:
        assert read(file)==s,file
export(here/'Recovery.html',offline)
if '--lab' in sys.argv:
    export(web/'recovery.html',html)
    export(web/'recovery.js',js)
print('Checked NGI 22, viewer bytes',len(offline.encode()))
