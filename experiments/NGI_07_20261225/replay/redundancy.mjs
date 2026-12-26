import {bankData} from './bank.mjs'
import {input as U,scale,observe,make} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {write,ratio,decode,local,tick,enroll} from './pilot-api.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const {abs,cos,sin,hypot,atan2,min,max,PI}=Math,D=PI/180
const wrap=t=>atan2(sin(t),cos(t))
const arg=v=>atan2(v[1],v[0])
const apply=(T,[x,y])=>T[0].map((v,n)=>x*v+y*T[1][n])
const mapData=o=>{
  const [x,y]=U.map(u=>apply(o.T,u))
  return {d:cos(arg(x)-arg(y)),p:arg(x),r:hypot(...x)/hypot(...y)}
}
// These two checks only receive current local readings, map and known policy.
function inspect(o,i,cap,g){
 const {d,p,r}=mapData(o)
 const m=local(o),w=abs(local(i))
 const odd=d>0
 const x=odd?2*m-p:p
 const angle=abs(wrap(2*x))/(odd?4:2)
 const [a,b]=U.map(u=>observe(o,u).gain)
 const expected=ratio(a,b,decode(m,w/2),d,cap,g)
 const mismatch=expected===null?Infinity:abs(Math.log(expected/r))
 const estimate=odd?wrap(m-wrap(2*x)/4):null
 return {estimate,odd,angle,mismatch,phaseAlarm:angle>1e-8,lengthAlarm:mismatch>1e-8}
}
const line=()=>({n:0,phaseAlarm:0,lengthAlarm:0,either:0,phaseErrorMax:0,phaseErrorMin:Infinity,maxFiniteLogMismatch:0})
function audit(stopAt){
 const bank=bankData()
 const count={clean:line(),common:line(),outer:line(),inner:line(),afterUndo:line(),alias90:line()}
 let firstLost=null,maxRepairedError=0
 for(const [n,{b,y,j}] of bank.entries()){
   const o=make('fixed',b.row,b.bearing),i=make('fixed',bank[7].b.row,.42)
   for(const [step,{k,t}] of b.lessons.entries()){
     const z=scale(b.axes[k],t)
     enroll(o,i,z,observe(o,z).response!==Math.sign(t)*y[k],step)
     tick(o,i,1)
     if(step%2)tick(o,i,4096)
   }
   const g=stopAt===9?5*D:0
   if(!write(o,i,j,stopAt,g))continue
   tick(o,i,4096)
   function probe(key,clock,degrees,both=false,cap=stopAt,guard=g){
     const faces=both?clock.pair:[clock.pair[0]]
     for(const f of faces)F.transform(f,'turn',degrees*D)
     const x=inspect(o,i,cap,guard)
     for(const f of faces)F.transform(f,'turn',-degrees*D)
     const q=count[key]
     q.n++
     q.phaseErrorMax=max(q.phaseErrorMax,x.angle/D)
     q.phaseErrorMin=min(q.phaseErrorMin,x.angle/D)
     if(Number.isFinite(x.mismatch))q.maxFiniteLogMismatch=max(q.maxFiniteLogMismatch,x.mismatch)
     q.phaseAlarm+=+x.phaseAlarm;q.lengthAlarm+=+x.lengthAlarm;q.either+=+(x.phaseAlarm||x.lengthAlarm)
     if(key==='inner'&&!x.lengthAlarm) firstLost??={n,j,r:mapData(o).r,x}
     return x
   }
   assert(probe('clean',i,0).odd)
   probe('common',i,113,true)
   probe('inner',i,1)
   const repaired=probe('outer',o,1)
   maxRepairedError=max(maxRepairedError,abs(wrap(repaired.estimate-local(o))))
   probe('alias90',o,90)
   assert(write(o,i,j))
   tick(o,i,4096)
   assert(!probe('afterUndo',o,1,false,Infinity,0).odd)
 }
 console.log(stopAt,count)
 assert.equal(count.clean.phaseAlarm,0)
 assert.equal(count.common.phaseAlarm,0)
 assert.equal(count.alias90.phaseAlarm,0)
 assert.equal(count.afterUndo.phaseAlarm,0)
 assert.equal(count.outer.phaseAlarm,count.outer.n)
 assert(maxRepairedError<1e-12)
 return {count,maxRepairedError,firstLost}
}
writeFileSync(new URL('redundancy.json',import.meta.url),JSON.stringify({cap9guard:audit(9),uncapped:audit(Infinity)},null,2)+'\n')
