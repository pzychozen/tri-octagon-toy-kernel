// Dimensionless feedback using only the sign of the force at the origin.
// Each row is an independent pose. Controls have exactly the same product.
import {defaults as p,trace,stability,driven,correct} from '../web/focus-field.js'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const file=new URL('../../046_Toroidal_Focus/feedback.csv',import.meta.url)
const rows=[]
function inspect(x,u){
 const {upper,lower,gain,normalized:a,zForce}=driven({...p,tilt:x},u)
 assert(Math.abs(upper*lower-(1-x*x))<1e-14)
 assert(Math.abs(zForce+2*p.H*(upper-lower)/(p.R**2+p.a**2+p.H**2)**2)<1e-12)
 // Scaling out the mean end strength requires scaling the integration time.
 const probe=sign=>trace(a,p.launch/Math.SQRT2,sign*p.launch/Math.SQRT2,{T:.8*gain,dt:.001,save:false})
 const pair=[probe(-1),probe(1)]
 const hits=3*pair.filter(v=>v.inside).length
 const dist=Math.max(...pair.map(v=>v.distance))
 return {upper,lower,product:upper*lower,zForce,hits,dist,equilibrium:stability(a).stable}
}
const limit=Math.atanh(.25)
for(let j=-50;j<=50;j++){
 const x=j/200,start=Math.atanh(x)
 for(const mode of ['unchanged','sign','deadband','wrongSign','badFirst','wideStep','equal']){
  const {u}=correct({...p,tilt:x},mode)
  const initial=inspect(x,start)
  const o=inspect(x,u)
  if(mode==='sign'){
   assert(Math.abs(u)<=limit/4096+1e-14)
   assert.equal(o.hits,6)
  }
  if(mode==='equal')assert(o.equilibrium&&o.hits===6)
  rows.push({x,mode,u,initialForce:initial.zForce,...o})
 }
}
for(const mode of new Set(rows.map(r=>r.mode))){
 const r=rows.filter(t=>t.mode===mode)
 console.log(mode,r.filter(t=>t.hits===6).length,'/ 101, max residual force',
    Math.max(...r.map(t=>Math.abs(t.zForce))),'max distance',Math.max(...r.map(t=>t.dist)))
}
const csv=[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file,csv)
else assert.equal(csv===readFileSync(file,'utf8').replaceAll('\r',''),true)
