// Construct legal first-write histories giving the same observations after
// different post-write faults. No grading value enters either repair rule.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {audit,centerMap} from './guard.mjs'
import {make,startRows,scale,rotate,observe,input as U} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {enroll,rel,local,tick,decoded,plan,payload} from './api.mjs'
import {D,wrap} from './trials.mjs'
const {cos,sin,sign,PI,atan2,abs,max}=Math
const H=PI/2,starts=startRows(968332,2)
const ray=t=>[cos(t),sin(t)]
const ang=([x,y])=>atan2(y,x)
const flatten=x=>Object.values(x).flat()
const diff=(x,y)=>max(...x.map((v,k)=>abs(v-y[k])))
function prepare(m,j,which,mode,{turn=0,invert=false,damage=0}={}){
 const o=make('fixed',starts[0],.426),i=make('fixed',starts[1],-.511)
 const k=H*j/255,B=decoded(m,k)
 const directions=[...U,ray(B.p+H-k),ray(B.p-H+k)]
 const labels=[...U.map(v=>sign(cos(m-ang(v)))),1,1]
 for(const [t,v] of directions.entries()){
   const u=scale(v,.5)
   enroll(o,i,u,observe(o,u).response!==labels[t],t)
   tick(o,i,t%2?4097:1)
 }
 const localM=rel(o),before=payload(i)
 assert(abs(wrap(m-localM))<1e-10)
 assert(before>>1===j)
 const message={j,tag:before%2?-1:1}
 const T=plan(o,message,which,9,5*D)
 assert(T)
 o.T=mode==='center'?centerMap(localM,j,T):T
 tick(o,i,4096)
 const expected=labels.map((v,k)=>k===which?-v:v)
 for(const [t,v] of directions.entries())for(const error of [-5,0,5]){
   assert.equal(observe(o,rotate(v,error*D)).response,expected[t])
 }
 const accepted=o.T
 if(invert)P.transform(i.pair[0],'turn',-2*local(i))
 if(turn)P.transform(o.pair[0],'turn',turn)
 if(damage)o.T=o.T.map(v=>rotate(v,damage))
 tick(o,i,4096)
 const now=rel(o),word=payload(i)
 const result=audit(now,o.T,{j:word>>1,tag:word%2?-1:1},{mode})
 const state=[...o.pair.flatMap(flatten),...i.pair.flatMap(flatten),...o.T.flat()]
 assert.equal(state.length,48)
 return {m,j,which,mode,directions,labels,expected,turn,invert,damage,accepted,message,now,word,result,state,
  repairError:result.delta===null?null:wrap(now-result.delta-m)}
}
function compare(a,b){
 const residual=diff(a.state,b.state)
 assert.equal(a.word,b.word);assert(residual<1e-11)
 assert.equal(a.result.state,b.result.state)
 return {a,b,residual}
}
const read=k=>JSON.parse(readFileSync(k+'.json'))
const ex=read('sensitivity').smallestFound[0]
const {m,msg:{j},angleDeg:q}=ex
const p=ang(ex.old[0])
const which=abs(wrap(p-2*m))>1?0:1
const rotation=compare(
 prepare(m,j,which,'center',{damage:q*D}),
 prepare(m+q*D/2,j,which,'center',{turn:-q*D/2}))
assert(abs(rotation.a.repairError)>D)
assert(abs(rotation.b.repairError)<1e-10)
const u=read('first').original_default_outer
const v=u.a.roots.find(r=>r.tag!==u.msg.tag)
const base=compare(
 prepare(u.m,u.msg.j,1,'default',{turn:u.mNow-u.m}),
 prepare(v.bearing,u.msg.j,0,'default',{turn:wrap(u.mNow-v.bearing),invert:true}))
const opposite=compare(
 prepare(m,j,which,'center',{turn:PI}),
 prepare(m+PI,j,which,'center'))
console.log({which,q,rotation:rotation.residual,base:base.residual,opposite:opposite.residual,estimate:rotation.a.repairError/D})
writeFileSync('collide.json',JSON.stringify({rotation,base,opposite},null,2)+'\n')
