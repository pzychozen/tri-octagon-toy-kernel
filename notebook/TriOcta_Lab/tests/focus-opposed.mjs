import {opposed,defaults as p,spatialError,field,trace,stability} from '../web/focus-field.js'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const file=new URL('../../046_Toroidal_Focus/opposed.csv',import.meta.url)
const rows=[]
for(let j=0;j<=50;j++){
 const x=j/200,a=opposed(p,x),b=opposed(p,-x),v=spatialError(p,x),w=spatialError(p,-x)
 const match={...p,strength:p.strength/a.m}
 assert.equal(a.c,b.c);assert.equal(a.atCenter,-b.atCenter || 0)
 assert.ok(Math.abs(v.before-w.before)<1e-10)
 assert.ok(Math.abs(field({...p,tilt:x},0,0).fz-stability({...p,tilt:x}).force)<1e-13)
 const path=(t,side=1)=>trace(t,p.launch/Math.SQRT2,side*p.launch/Math.SQRT2,{dt:.001,save:false})
 const up=path({...p,tilt:x}),down=path({...p,tilt:-x},-1)
 const q=trace(match,p.launch/Math.SQRT2,p.launch/Math.SQRT2,{dt:.001,T:.8*a.m,save:false})
 assert(q.inside && a.afterStable)
 if(j===20)assert(!up.inside&&!down.inside&&Math.abs(up.z+down.z)<1e-6)
 const n=256,curve=Array.from({length:n},(_,k)=>opposed(p,x*Math.sin(2*Math.PI*k/n)))
 const mean=f=>curve.reduce((s,o)=>s+f(o),0)/n
 assert.ok(Math.abs(mean(o=>(o.c-1+x*x/2)**2)-a.cycleVariance)<1e-13)
 assert.ok(Math.abs(Math.sqrt(mean(o=>o.atCenter**2))-a.forceRMS)<1e-12)
 rows.push({x,product:a.c,centerZForce:a.atCenter,zPlus:up.z,zMinus:down.z,equalDrive:a.m,zEqual:q.z,rms:v.before,equalRMS:v.after,cycleVar:a.cycleVariance,cycleForceRMS:a.forceRMS})
}
const csv=[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file,csv)
else assert.equal(csv===readFileSync(file,'utf8').replaceAll('\r',''),true)
console.log('51 frozen settings and 256 phases each. At 10%:',rows[20])
const sizes=[]
for(const k of [.5,.75,1,1.25,1.5,1.75,2]){
 const y={...p,r:p.r*k,b:p.b*k,strength:p.strength*k**4},s=stability(y)
 for(const key of ['radial','axial'])assert(Math.abs(s[key]-stability(p)[key])<1e-10)
 const list=[]
 for(let i=1;i<=200;i++){
  const z=i*.001/Math.SQRT2
  const t=trace(y,z,z,{dt:.001,save:false})
  if(t.inside)list.push(i)
 }
 sizes.push({k,r:y.r,b:y.b,strength:y.strength,radial:s.radial,axial:s.axial,inside:list.length,last:list.at(-1)*.001})
}
const sz=[Object.keys(sizes[0]),...sizes.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
const out=new URL('../../046_Toroidal_Focus/scales.csv',import.meta.url)
if(process.argv.includes('--write'))writeFileSync(out,sz)
else assert.equal(sz===readFileSync(out,'utf8').replaceAll('\r',''),true)
console.table(sizes.map(({k,inside,last})=>({k,inside,last})))
