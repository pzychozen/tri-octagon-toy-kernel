import {defaults as d,stability,trace,atGrid,field,bundle} from '../web/focus-field.js'
import {fit,panelDistance} from '../web/focus-fit.js'
import {scan,reading} from '../web/focus-run.js'
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
const root=new URL('../../046_Toroidal_Focus/',import.meta.url)
mkdirSync(root,{recursive:true})
function save(name,data){
 const url=new URL(name,root)
 if(process.argv.includes('--check'))assert.equal(data===readFileSync(url,'utf8').replaceAll('\r',''),true,'mismatch '+name)
 else writeFileSync(url,data)
}
function csv(file,rows){
 const keys=Object.keys(rows[0])
 save(file,[keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(',')),''].join('\n'))
}
const s=stability(d)
const point={...d,q:0,g:0,R:.41,a:.06,H:.35,r:panelDistance*(2-Math.SQRT2),b:panelDistance*(Math.SQRT2-1)}
assert(fit(point).fits&&Math.abs(fit(point).waistMargin)<1e-10)
const spot=[]
const inputs={balanced:{},zero:{strength:0},weak:{strength:.001},strong:{strength:.012},split:{tilt:.08},far:{launch:.13},tangent:point,point:{q:0,g:0},small:{r:.06},wide:{r:.2},equal:{strength:s.equal}}
for(const [test,p0] of Object.entries(inputs)){
 const p={...d,...p0},a=stability(p),f=fit(p)
 const run=bundle(p)
 const chk=bundle(p,[1,1,1],{dt:.001})
 assert.equal(run.hits,chk.hits)
 for(const k of [0,1]){
  const t=run.paths[k],q=chk.paths[k]
  assert.equal(t.status==='escape',q.status==='escape')
  assert(t.maxRise<1e-10)
  spot.push({test,...p,upper:k===0,clear:f.clear,fits:f.fits,...a,finalX:t.x,finalZ:t.z,end:t.status,dist:t.distance,fineDist:q.distance,hits:run.hits})
 }
}
csv('probes.csv',spot)
const rows=[],counts={},radii=[],N=96,M=72
let positive=0,caught=0,localOnly=0,nonlocal=0,unresolved=0,escaped=0
for(let j=0;j<=M;j++)for(let i=0;i<=N;i++){
 const p=atGrid(d,i/N,j/M),m=stability(p),g=fit(p)
 const t=trace(p,p.launch/Math.SQRT2,p.launch/Math.SQRT2,{save:false})
 const key=m.state;counts[key]=(counts[key]||0)+1
 if(t.status==='unresolved')unresolved++
 if(t.status==='escape')escaped++
 if(m.stable){positive++;if(!t.inside)localOnly++}
 if(t.inside){caught++;if(!m.stable)nonlocal++}
 rows.push({r:p.r,strength:p.strength,fit:g.fits,clearance:g.clearance,radial:m.radial,axial:m.axial,state:key,dist:t.distance,end:t.status,inside:t.inside})
}
csv('map.csv',rows)
for(let j=0;j<=200;j++){
 const launch=.001*j
 const t=trace(d,launch/Math.SQRT2,launch/Math.SQRT2,{save:false})
 const q=trace(d,launch/Math.SQRT2,launch/Math.SQRT2,{dt:.001,save:false})
 radii.push({launch,end:t.status,dist:t.distance,inside:t.inside,fineEnd:q.status,fineDist:q.distance,fineInside:q.inside})
}
csv('launch.csv',radii)
const section=[]
for(const z of [.03,.06,.12,.24,.36,.45,.5,.53,.548,.6])for(const x of [0,.0001,.01,.05,.09,.14,.2,.25]){
 const t=trace(d,x,z,{save:false}),q=trace(d,x,z,{save:false,dt:.001})
 section.push({x,z,end:t.status,inside:t.inside,dist:t.distance,fineEnd:q.status,fineInside:q.inside})
}
csv('boundary.csv',section)
const history=JSON.parse(readFileSync(new URL('../runs/20261224-221506-46baac/result.json',import.meta.url))).series
const summary={defaults:d,local:s,fit:fit(d),point:fit(point),grid:{N:N+1,M:M+1,counts,total:rows.length,geometric:rows.filter(r=>r.fit).length,positive,caught,localOnly,nonlocal,unresolved,escaped},
 reach:{last:radii.filter(v=>v.inside).at(-1).launch,fine:radii.filter(v=>v.fineInside).at(-1).launch,changed:radii.filter(v=>v.inside!==v.fineInside).length},history:scan(history)}
save('report.json',JSON.stringify(summary,null,2)+'\n')
console.log(summary.grid,summary.reach,s)
console.table(spot.filter(t=>t.upper).map(({test,hits,dist,end,radial,axial})=>({test,hits,dist,end,radial,axial})))
assert.equal(spot[0].hits,6);assert.equal(spot[2].hits,0);assert.equal(spot[6].hits,0)
assert.equal(summary.history.total,5000)
assert(Math.abs(reading(history,554).commonShare-.999858624)<1e-7)
