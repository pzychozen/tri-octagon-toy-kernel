// Run with the local lab server on the supplied port.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {bearings,orders,mapValue,attractors,phaseStudy} from '../web/rhythm-math.js'
function table(file){
 const [header,...rows]=readFileSync(new URL('../../040_Reciprocal_Maps_and_Toroidal_Flow/'+file+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
 const keys=header.split(',')
 return rows.map(row=>Object.fromEntries(row.split(',').map((v,i)=>[keys[i],+v])))
}
const near=(x,y,e=1e-11)=>assert.ok(Number.isFinite(x)&&Math.abs(x-y)<e,x+' != '+y)
const p={A:.01,gamma:1,k0:1,phi0:0,eta:.95,cutoff:20}
let delta=0,meanError=0,past=0
for(const ref of table('collapse_times')){
 const d=phaseStudy({...p,eta:ref.eta})
 near(d.T,ref.T,1e-9);near(d.turns,ref.pi_turns);near(d.rows.at(-1)[9],ref.time_mean_cos)
 if(!ref.eta)near(d.T,d.T0)
 assert.equal(d.full.length,17)
}
const archive=table('transport_scan')
assert.equal(archive.length,540)
for(const ref of archive){
 const d=phaseStudy({...p,gamma:ref.gamma,k0:ref.k0,phi0:ref.phi0*180/Math.PI})
 const last=d.rows.at(-1)
 delta=Math.max(delta,Math.abs(d.T-ref.T))
 meanError=Math.max(meanError,Math.abs(last[9]-ref.time_mean_cos))
 near(d.turns,ref.turns,1e-9);near(last[5],0);assert.equal(last[6],null)
 near(last.slice(11).reduce((s,v)=>s+v),d.T,1e-10)
 near(d.rows[d.cutIndex][2],Math.min(d.T,20),1e-9)
 for(const c of d.full){near(c[8],0);near(c[11],0);near(c[10],-d.rate*Math.PI)}
 assert.equal(+(d.T>20),ref.past20);past+=+(d.T>20)
}
console.log({trials:archive.length,past,delta,meanError})
assert.equal(past,539);assert.ok(delta<1e-8&&meanError<1e-8)
for(const gamma of [.01,26])for(const phi0 of [0,15,174])for(const A of [.005,.05]){
 const d=phaseStudy({...p,gamma,phi0,A,eta:.99,k0:.8})
 assert.ok(d.T>d.T0/1.99&&d.T<d.T0/.01)
 assert.ok(d.rows.every((r,i)=>!i||r[2]>d.rows[i-1][2]&&r[5]<d.rows[i-1][5]))
 near(d.cycles.at(-1)[7],d.T)
}
const A=Math.PI,B=Math.E
for(const [a,b,n] of [[A,B,3],[3,4,1],[2,3,1],[4.99,0,3]]){
 for(const x0 of [.01,.86,1,1.3,100]){
   const d=attractors({A:a,B:b,x0,steps:350})
   assert.equal(d.roots.length,n)
   for(const [x] of d.roots)near(mapValue(x,a,b),x)
   for(const r of d.rows)near(r[5],0)
   if(a!==3)near(d.rows.at(-1)[1],d.limit,1e-10)
   if(a===A)near(d.outer,2.224315433,1e-8)
 }
}
const v=[1,2,-3,-3,2,1],w=v.map(x=>-x),z=[1,1,1,1,1,1]
const params={lag:1,span:100,component:'real'}
const toy=bearings([v,w,v,z,null],params)
assert.equal(toy.valid,2);assert.deepEqual(toy.med.map(Math.round),[1,1,0,0])
assert.deepEqual(bearings([v,w,v],{...params,lag:2}).med,[0,0,0,0])
const url='http://127.0.0.1:'+(process.argv[2]||49739)+'/api/'
const {token}=await (await fetch(url+'init')).json()
const response=await fetch(url+'sims',{method:'POST',headers:{'Content-Type':'application/json','X-Lab':token},body:JSON.stringify({source:'archive',trace:true,seed:24,eps:.0002,g:.6668})})
const {omega,phi_index,params:inputs}=await response.json()
assert.ok(omega)
const clock=bearings(omega,{...params,component:'clock',ticks:inputs.d24_steps},phi_index)
near(clock.med[2],1);near(clock.med[3],0);assert.equal(clock.valid,100)
for(const component of ['A','B','C']){
 const channel=bearings([v,w,v,z],{...params,component})
 near(channel.rows[1][5],1);near(channel.rows[1][8],1);near(channel.rows[1][11],0)
}
const pair=bearings(omega,{...params,lag:2})
console.log('Two updates',pair.med)
const ref=table('bearing_study').find(r=>r.seed===24)
for(const component of ['real','imag']){
 const d=bearings(omega,{...params,component})
 assert.equal(d.valid,100)
 orders.forEach((m,j)=>near(d.med[j],ref[component+'_m'+m]))
 for(const r of table('seed24_bearings'))orders.forEach((m,j)=>{
   const key=component+'_m'+m
   near(d.rows[r.step][5+j*3],r[key]);near(d.rows[r.step][3+j*3],r[key+'_cos'])
 })
 console.log(component,d.med)
}
console.log('Rhythm checks passed')
