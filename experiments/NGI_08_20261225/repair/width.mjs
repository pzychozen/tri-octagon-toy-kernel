// An inaccurate width can produce the right phase repair but still poison
// the next plan. Grade separately for an undo and for the other primary.
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {trials,D} from './trials.mjs'
import {audit,centerMap} from './guard.mjs'
import {plan} from './api.mjs'
import {observe,rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
const {PI,abs,round}=Math
const tables=[],examples={}
for(const fresh of [false,true]){
 const bank=fresh?'fresh':'original',table={}
 for(const {m,T:initial,o,n,d,message:msg,z,fault} of trials(fresh)){
   const T=centerMap(m,msg.j,initial)
   function row(key){
    return table[key]??={bank,key,n:0,reject:0,accepted:0,wrongBearing:0,undo:0,badUndo:0,other:0,badOther:0,
      otherMarginLoss:0}
   }
   function run(key,j){
    const r=row(key),word={j,tag:msg.tag}
    r.n++
    const verdict=audit(m+fault,T,word,{mode:'center'})
    if(verdict.delta===null){r.reject++;return}
    r.accepted++
    if(abs(verdict.delta-fault)>1e-9){r.wrongBearing++;return}
    // Counterfactual grader. Apply the admitted candidate to the analytic
    // template at the mathematically recovered phase, without a second hold.
    for(const other of [false,true]){
      const idx=other?1-d.j:d.j
      const v=plan({pair:o.pair,T},word,idx,other?9:Infinity,other?5*D:0)
      if(!v)continue
      r[other?'other':'undo']++
      const signed=d.labels.map((h,k)=>other&&k<2?-h:h)
      const valid=e=>d.b.axes.every((u,k)=>observe({pair:o.pair,T:v},rotate(u,e*D)).response===signed[k])
      if(!valid(0)){
        r[other?'badOther':'badUndo']++
        const id=key+(other?'Other':'Undo')
        examples[id]??={n,bank,msg,word,T,v,m,fault,verdict,signed,gains:d.b.axes.map(u=>observe({pair:o.pair,T:v},u).gain)}
      }else if(other&&(!valid(-5)||!valid(5)))r.otherMarginLoss++
    }
   }
   run('intact',msg.j)
   for(const j of [msg.j-1,msg.j+1])run('adjacent',j)
   for(const s of [-1,1])run('oneDegree',round((z.B.h*2+s*D)*255/PI))
   for(let j=1;j<255;j++)if(j!==msg.j)run('allOthers',j)
 }
 assert.equal(table.intact.undo,table.intact.n)
 assert.equal(table.intact.badUndo+table.intact.badOther+table.intact.otherMarginLoss,0)
 tables.push(...Object.values(table))
}
writeFileSync('width.json',JSON.stringify({tables,examples},null,2)+'\n')
console.log(tables)
