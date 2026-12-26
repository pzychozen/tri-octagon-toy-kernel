// Offline scoring around the reviewed pilot API. Each case is a fresh start.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {make,observe,input as U,scale,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {plan,enroll,local,tick,recover,write} from './pilot-api.mjs'
const {bank}=JSON.parse(readFileSync(new URL('../../NGI_05_20261225/continuous/results/design.json',import.meta.url)))
const {abs,max,min,PI,sin,cos,atan2}=Math,D=PI/180
const ray=t=>[cos(D*t),sin(D*t)]
const ang=([x,y])=>atan2(y,x)/D
const wrap=x=>atan2(sin(D*x),cos(D*x))/D
const delta=(x,y)=>max(...x.map((a,k)=>abs(y[k]-a)))
const fits=(axes,y)=>{
 const p=axes.map((v,k)=>ang(scale(v,y[k]))).sort((a,b)=>a-b)
 return max(...p.map((a,j)=>(p[j+1]??p[0]+360)-a))>180+1e-10
}
function train(b,y,flip=-1){
 const o=make('fixed',b.row,b.bearing),i=make('fixed',bank[7].row,.42)
 const inputs=[]
 for(const [n,{k,t}] of b.lessons.entries()){
   const z=scale(b.axes[k],t)
   const wrong=(observe(o,z).response!==Math.sign(t)*y[k])!==(n===flip)
   inputs.push({z,wrong})
   try{enroll(o,i,z,wrong,n)}
   catch(e){if(e.code!=='ERR_ASSERTION'||!String(e.message).includes('B&&meet(A,B)'))throw e
     return {rejected:n+1,inputs}}
   tick(o,i,1)
   if(n%2)tick(o,i,4096)
 }
 return {o,i,inputs}
}
function readings({o,i}){
 const vec=[o,i].flatMap(c=>c.pair.flatMap(f=>[...f.x,...f.y,f.h,f.v,f.counter,f.m,f.z])).concat(o.T.flat())
 const powers=[o,i].flatMap(c=>observe(c,U[0]).powers)
 return {local:[local(o)/D,local(i)/D],vec,powers}
}
function bitStudy(){
 const totals={valid:0,attempts:0,detected:[0,0,0,0],undetectable:0}
 let conflict,collision
 for(const [g,b] of bank.entries())for(let mask=0;mask<16;mask++){
   const y=b.axes.map((_,k)=>(mask>>k)&1?-1:1)
   if(!fits(b.axes,y))continue
   totals.valid++
   for(const [n,{k}] of b.lessons.entries()){
     totals.attempts++
     const alt=y.map((x,j)=>k===j?-x:x)
     const s=train(b,y,n)
     const rec={g,mask,flipAt:n+1,k,y,alt,inputs:s.inputs}
     if(!fits(b.axes,alt)){
       assert(s.rejected===3||s.rejected===4)
       totals.detected[s.rejected-1]++
       conflict??={...rec,alarmAt:s.rejected}
     }else{
       assert(!s.rejected)
       const clean=train(b,alt)
       assert.deepEqual(s.inputs,clean.inputs)
       assert.deepEqual(readings(s),readings(clean))
       const actual=b.axes.map(z=>observe(s.o,z).response)
       assert.deepEqual(actual,alt)
       totals.undetectable++
       collision??={...rec,actual,local:readings(s).local}
     }
   }
 }
 assert.equal(totals.valid,512)
 assert.equal(totals.undetectable,1024)
 return {totals,conflict,collision}
}
function trial(center,k,outer=0,inner=0){
 const axes=U.concat([ray(center-(90-k)),ray(center+(90-k))])
 const b={...bank[2],axes,lessons:axes.map((_,k)=>({k,t:.5}))}
 const {o,i}=train(b,[1,1,1,1])
 const initial=readings({o,i}).local
 const initialAccept=!!plan(o,i,1,9,0)
 F.transform(o.pair[0],'turn',outer*D);F.transform(i.pair[0],'turn',inner*D)
 tick(o,i,4096)
 const before=readings({o,i})
 const B=recover(o,i)
 const known=[B.p/D,B.h/D]
 const acted=write(o,i,1,9,0)
 tick(o,i,4096)
 const gains=axes.map(u=>observe(o,u).gain)
 const normal=ang(o.T.map(u=>u[0]*cos(local(o))+u[1]*sin(local(o))))
 return {center,k,outer,inner,initial,initialAccept,before,known,acted,gains,normal,aspect:aspect(o.T)}
}
function twin(x,y){
 const stateError=delta(x.before.vec,y.before.vec),powerError=delta(x.before.powers,y.before.powers)
 assert(stateError<1e-12&&powerError<1e-12)
 assert(!x.initialAccept&&y.initialAccept&&x.acted&&y.acted)
 assert(x.gains[2]<0&&y.gains[2]>0&&x.gains[3]>0&&y.gains[3]>0)
 return {stateError,powerError,slipped:x,valid:y}
}
const out={
 inner:twin(trial(-60,38.25,0,1),trial(-60,38.75)),
 outer:twin(trial(-79.5,60,1),trial(-76.5,60)),
}
for(const key of ['inner','outer']){
 const {stateError,powerError,slipped:x,valid:y}=out[key]
 console.log(key,stateError,powerError,x.normal,x.gains,y.gains)
}
out.bits=bitStudy()
console.log(out.bits.totals)
writeFileSync(new URL('detect.json',import.meta.url),JSON.stringify(out,null,2)+'\n')
