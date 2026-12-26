// Post-write regression. Uses local angle and T only for correction.
// The source histories always have interior codes, a known public premise.
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {trials,D,wrap} from './trials.mjs'
import {centerMap} from './guard.mjs'
import {plan,rel,tick} from './api.mjs'
import {envelope} from './envelope.mjs'
import {observe,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {abs,max,PI,cos,atan2}=Math
const tables=[],examples={}
for(const fresh of [false,true]){
 const bank=fresh?'fresh':'original'
 const r={bank,n:0,unique:0,identifiedWidth:0,compatible:0,first:0,repair:0,undo:0,peakAspect:0,peakGainError:0,peakPhaseError:0}
 for(const {m,T:initial,i,o,n,d,message:msg,z,fault} of trials(fresh,true)){
  // Convert the first proposal before any time advances under that map.
  const T=centerMap(rel(o),msg.j,initial)
  o.T=T
  r.n++
  r.peakAspect=max(r.peakAspect,aspect(T))
  tick(o,i,4096)
  const grade=(g,j)=>{
    for(const [index,u] of d.b.axes.entries()){
      const s=d.labels[index]*(j===index?-1:1)
      for(const deg of (g?[-5,0,5]:[0]))if(observe(o,rotate(u,deg*D)).response!==s)return false
      if(index<2){
       const err=abs(observe(o,u).gain-(j===index?-1:1)*cos(m-atan2(u[1],u[0])))
       r.peakGainError=max(err,r.peakGainError)
       if(err>=1e-9)return false
      }
    }
    return true
  }
  r.first+=+grade(true,d.j)
  F.transform(o.pair[0],'turn',fault)
  // From here to the graded checks, no inner signal enters the repair
  // or the map chosen for the separately requested undo.
  const roots=envelope(rel(o),o.T)
  if(roots.length!==1)continue
  r.unique++
  const [q]=roots
  r.compatible+=q.count
  r.identifiedWidth+=+(q.count===1)
  F.transform(o.pair[0],'turn',-q.delta)
  const pe=abs(wrap(rel(o)-m))
  r.peakPhaseError=max(r.peakPhaseError,pe)
  r.repair+=+(pe<1e-9)
  const next=plan(o,{j:q.low,tag:q.tag},d.j,Infinity,0)
  if(!next)continue
  o.T=next
  tick(o,i,4096)
  r.undo+=+grade(false,null)
 }
 tables.push(r)
 assert.equal(r.n,r.first)
 assert.equal(r.n,r.undo)
 assert.equal(r.n,r.repair)
}
writeFileSync('live.json',JSON.stringify(tables,null,2)+'\n')
console.log(tables)
