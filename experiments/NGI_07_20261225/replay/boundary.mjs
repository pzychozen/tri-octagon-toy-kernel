// Enrollment schedule test, scoped to the reviewed NGI 07 pilot.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {Worker,isMainThread,workerData,parentPort} from 'node:worker_threads'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {input as U,scale,observe,make,rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {write,local,tick,enroll,recover} from './pilot-api.mjs'
const {abs,min,max,sin,cos,hypot,atan2,PI}=Math,D=PI/180
const ray=t=>[cos(t*D),sin(t*D)]
const wrap=x=>atan2(sin(x),cos(x))
const angle=v=>atan2(v[1],v[0])
const axis=v=>U.findIndex(([x,y])=>abs(v[0]*y-v[1]*x)/hypot(...v)<1e-10)
function earlyCheck([u,v]){
  // First two presentations must include both known lines, in either order.
  return axis(u)<0||axis(v)<0||axis(u)===axis(v)
}
function learn(d,lessons){
 const {b,inside,group,labels}=d,o=make('fixed',b.row,b.bearing),i=make('fixed',inside,.271+group)
 let third=null
 for(const [step,{k,t}] of lessons.entries()){
   const z=scale(b.axes[k],t)
   const correct=Math.sign(t)*labels[k]
   const wrong=observe(o,z).response!==correct
   try{enroll(o,i,z,wrong,step)}
   catch(e){
     assert(e.code==='ERR_ASSERTION'&&/B&&meet/.test(e.message),e)
     return {step:step+1,third}
   }
   tick(o,i,1)
   if(step%2)tick(o,i,4096)
   if(step===2){
     const p=angle(scale(z,correct)),B=recover(o,i)
     third={w:local(i)/D,angleError:abs(wrap(B.p-p)),widthError:abs(B.h-PI/2)}
   }
 }
 return {o,i,third}
}
function study(fresh,shift){
 const cases=designs(fresh),out={fresh,shift,total:cases.length,alarm:0,step3:0,step4:0,complete:0,
   preWrong:0,accepted:0,acceptedFromCorrect:0,successful:0,lossLater:0,lossFromCorrect:0,refused:0,
   firstBad:null,halfCircle:{count:0,negative:0,maxPhaseErrorRad:0,maxWidthErrorRad:0}}
 for(const d of cases){
   const {b,group,code,j,labels,requested}=d
   const steps=(shift?[0,2,1,3]:[0,1,2,3]).map(k=>b.lessons[k])
   const shown=steps.map(({k,t})=>scale(b.axes[k],t))
   out.alarm+=+earlyCheck(shown)
   // Observe the detector in parallel, never use it to mask a bad lesson.
   const {o,i,step,third}=learn(d,steps)
   if(third){
     const c=out.halfCircle
     c.count++
     c.negative+=+(third.w<0)
     c.maxPhaseErrorRad=max(c.maxPhaseErrorRad,third.angleError)
     c.maxWidthErrorRad=max(c.maxWidthErrorRad,third.widthError)
   }
   if(step){out['step'+step]++;continue}
   out.complete++
   const before=b.axes.map(u=>observe(o,u)),prior=before.every((v,k)=>v.response===labels[k])
   out.preWrong+=+!prior
   const accepted=write(o,i,j)
   tick(o,i,4096)
   if(!accepted){out.refused++;continue}
   out.accepted++
   out.acceptedFromCorrect+=+prior
   const after=b.axes.map(u=>observe(o,u))
   const signs=after.every((x,k)=>x.response===requested[k]&&[1.25,-.95].every(t=>observe(o,scale(b.axes[k],t)).response===requested[k]*Math.sign(t)))
   const gains=U.every((_,k)=>abs(after[k].gain-before[k].gain*(k===j?-1:1))<1e-9)
   out.successful+=+(prior&&signs&&gains)
   const damage=after.slice(2).some((x,k)=>x.response!==labels[k+2])
   out.lossLater+=+damage
   out.lossFromCorrect+=+(prior&&damage)
   if(prior&&damage)out.firstBad??={group,code,j,sequence:steps.map(x=>x.k),labels,requested,before:before.map(x=>x.gain),after:after.map(x=>x.gain)}
 }
 assert.equal(out.alarm,shift?1024:0)
 assert.equal(out.step3+out.step4+out.complete,1024)
 assert(out.halfCircle.maxPhaseErrorRad<1e-10&&out.halfCircle.maxWidthErrorRad<1e-10)
 if(!shift)assert(out.successful===512&&out.accepted===512)
 return out
}
function special(){
 const d=designs(false)[0]
 function prep(axes){
   const b={...d.b,axes,lessons:axes.map((_,k)=>({k,t:.5}))}
   return {...d,b,labels:[1,1,1,1]}
 }
 const overlap=.003,center=30-overlap
 const t=prep([...U,ray(center-30),ray(center+30)])
 const {o,i,third}=learn(t,t.b.lessons)
 const state=()=>{
   const B=recover(o,i)
   return {m:local(o)/D,center:B.p/D,signals:t.b.axes.map(u=>observe(o,u).response)}
 }
 const before=state()
 F.transform(o.pair[0],'turn',.002*D)
 tick(o,i,4096)
 const after=state()
 assert(before.signals.every(x=>x===1)&&after.signals[1]===-1)
 const repeated=prep([...U,U[1],ray(-30)])
 const runs=[[0,1,2,3],[0,2,1,3]].map(a=>{
   const steps=a.map(k=>repeated.b.lessons[k])
   const shown=steps.map(({k,t})=>scale(repeated.b.axes[k],t))
   const {o,i}=learn(repeated,steps)
   return {alarm:earlyCheck(shown),shown,readings:[local(o),local(i)]}
 })
 assert.deepEqual(runs[0],runs[1])
 assert(!runs[0].alarm)
 return {overlap,third,before,after,repeated:runs}
}
if(!isMainThread)parentPort.postMessage(study(...workerData))
else{
 const run=workerData=>new Promise((ok,fail)=>new Worker(new URL(import.meta.url),{workerData}).on('message',ok).on('error',fail))
 const tests=await Promise.all([run([false,false]),run([false,true]),run([true,false]),run([true,true])])
 const out={tests,special:special()}
 writeFileSync(new URL('boundary.json',import.meta.url),JSON.stringify(out,null,2)+'\n')
 console.log(JSON.stringify(out))
}
