import {readFileSync,writeFileSync} from 'node:fs'
import {gate} from '../../TriOcta_Lab/web/inner-gate.js'
import {frame,ratio} from '../../TriOcta_Lab/web/cube-math.js'
import {trial} from '../../TriOcta_Lab/web/gate-trial.js'
const src=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame({vertices:src.shell,faces:src.faces})
const out=['window,s,tick,theta,ratio,outer_width,inner_radius,g,flag0,flag1,flag2,peak']
function row(window,s,tick,theta){
  const q=gate(F,s,theta),p=q.panels[0]
  if(q.panels.some(a=>a.count!==p.count))throw Error('panel disagreement')
  const w=ratio(theta)**(-.5)
  out.push([window,s,tick,theta,ratio(theta),w,w*q.inner.r,+!!p.count,...q.panels.map(a=>a.active.join('|')),p.peak].join(','))
}
for(let k=-61;k<=257;k++)for(const s of [.78,.84])row('base',s,k,28.5+.5*k)
for(const n of [1,3,7,14,28,64])for(let k=-1;k<=n;k++)row('w'+n,.84,k,30+(k-(n-1)/2)*3.4/n)
for(const t of [28.5,31.5])for(let k=0;k<7;k++)row('pose'+t,.84,k,t)
writeFileSync('schedule.csv',out.join('\n')+'\n')
const r=trial(.84,.98,.15,true,42)
r.test.forEach(q=>delete q.example)
writeFileSync('044_control.json',JSON.stringify(r,null,2))
