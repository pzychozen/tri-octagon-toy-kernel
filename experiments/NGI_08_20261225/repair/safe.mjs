import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {trials,D,wrap} from './trials.mjs'
import {centerMap} from './guard.mjs'
import {plan} from './api.mjs'
import {observe,rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {envelope} from './envelope.mjs'
const {abs,PI}=Math
const tables=[],examples={}
for(const fresh of [false,true]){
 const bank=fresh?'fresh':'original'
 const r={bank,n:0,unique:0,identifiedWidth:0,compatible:0,wrongBearing:0,undo:0,badUndo:0,other:0,badOther:0,otherMarginLoss:0}
 for(const {m,T:initial,o,n,d,message:msg,z,fault} of trials(fresh)){
   r.n++
   const T=centerMap(m,msg.j,initial)
   const roots=envelope(m+fault,T)
   assert(roots.length>0)
   if(roots.length!==1)continue
   r.unique++
   const [q]=roots
   r.compatible+=q.count
   if(q.count===1)r.identifiedWidth++
   else examples[bank]??={n,m,msg,q}
   if(abs(q.delta-fault)>1e-9){r.wrongBearing++;continue}
   const word={j:q.low,tag:q.tag}
   for(const other of [false,true]){
      const idx=other?1-d.j:d.j
      const v=plan({pair:o.pair,T},word,idx,other?9:Infinity,other?5*D:0)
      if(!v)continue
      r[other?'other':'undo']++
      const signed=d.labels.map((h,k)=>other&&k<2?-h:h)
      const valid=e=>d.b.axes.every((u,k)=>observe({pair:o.pair,T:v},rotate(u,e*D)).response===signed[k])
      if(!valid(0))r[other?'badOther':'badUndo']++
      else if(other&&(!valid(-5)||!valid(5)))r.otherMarginLoss++
   }
 }
 tables.push(r)
 assert.equal(r.wrongBearing+r.badOther+r.badUndo+r.otherMarginLoss,0)
}
writeFileSync('safe.json',JSON.stringify({tables,examples},null,2)+'\n')
console.log(tables)
