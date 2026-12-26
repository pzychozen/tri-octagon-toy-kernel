"""Assemble the offline viewer and optional local Lab copy from the actual 043 modules."""
from pathlib import Path
import json, csv, sys, re
here=Path(__file__).resolve().parent
book=here.parents[1]/'notebook'
web=book/'TriOcta_Lab/web'
def read(p):
    return p.read_text(encoding='utf8')
g=json.loads(read(book/'043_Monster_Cube/geometry.json'))
def rows(name):
    return csv.DictReader(read(here/name).splitlines())
data={'pairs':{r['kind']:int(r['pairPass']) for r in rows('pair/scores.csv')},'traces':{}}
for name in ['reference.csv','controls/align.csv']:
    for r in rows(name):
        if name.startswith('controls') and r['payload'] not in ('matched','matched47'):
            continue
        key=f"{int(r['seed'])//1000}_{r['scope']}_{r['payload']}"
        values=data['traces'].setdefault(key,[0]*5)
        for j,k in enumerate(['n','original','D','shapeParityD','pairedHalf']):
            values[j]+=int(r.get(k,0))
assert data['traces']['15_all_own90']==[88398,0,88398,15857,15857]
assert data['traces']['15_all_matched'][-1]==11690
def module(name,symbols,pre=''):
    code=read(web/name).replace('export ','')
    code=re.sub(r"^import .*?\n","",code,flags=re.M)
    return "(()=>{\n"+pre+code+"\nreturn {"+symbols+"}\n})()"
events=list(rows('tracking/seed24.csv'))
data['events']=[{k:(v if k=='verdict' else int(v)) for k,v in r.items()} for r in events[:240]]
assert len(data['events'])==240 and events[157]['verdict']=='received'
flow=read(web/'return-flow.js')
flow=flow[flow.index("const {PI,cos"):flow.index('export function readZ')].replace('export ','')
flow="const Flight=(()=>{"+flow+"\nreturn {path,gaps,az,R,r}})();\n"
geom=module('cube-math.js','frame,V,I,wires,flags,tetra,geometry,arc,ratio,phaseFor,rad,turn,finiteMargin,mul,add,dot,cross,unit,sub')
gate=module('inner-gate.js','pose,gate,intervals,supports,mod,lower,upper','const {arc,flags,finiteMargin,turn,ratio,phaseFor,rad}=M;\n')
js='(function(){\n"use strict";\nconst M='+geom+',G='+gate+',mesh='+json.dumps({'vertices':g['shell'],'faces':g['faces']})+',evidence='+json.dumps(data)+';\n'+flow+read(here/'view.js')+'\n})();'
html=read(here/'template.html')
offline=html.replace('<script src="rhombic.js"></script>','<script>'+js+'</script>')
def export(file,s):
    if '--write' in sys.argv:
        file.write_text(s,encoding='utf8',newline='\n')
    else:
        assert read(file)==s,file
export(here/'Rhombi.html',offline)
if '--lab' in sys.argv:
    focus='<button id="focus">Follow #142</button>'
    link='<a href="listening.html" style="color:var(--jade)" target="_blank" rel="noopener">Arrival pins ↗</a>'
    export(web/'rhombic.html',html.replace(focus,focus+link))
    export(web/'rhombic.js',js)
print('Checked 043 geometry and NGI 20 evidence. Offline HTML bytes',len(offline.encode()))
