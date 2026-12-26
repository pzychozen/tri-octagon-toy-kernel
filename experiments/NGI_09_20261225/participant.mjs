// Only public source tags and delivered advice enter the offer phase.
// Only the implemented action and its one delayed outcome enter the next.
import {learner,initial,methods} from './learner.mjs'
import assert from 'node:assert/strict'
let bank,stats,step=-1,phase='init'
process.on('message',({op,payload})=>{
 assert.equal(op,phase)
 if(op==='init'){
  const {seed,size,policies}=payload
  stats=Object.fromEntries(policies.map(p=>[p,{update:0,cross:0,hold:0,holds:0}]))
  bank=Array.from({length:size},(_,h)=>{
   const rows=initial(seed,h)
   return policies.map(n=>learner(n,h,seed,rows,stats[n]))
  })
  phase='offer';process.send(true);return
 }
 if(op==='offer'){
   step++;phase='outcome'
   process.send(bank.flatMap((b,h)=>b.map(m=>m.offer(...payload[h]))))
   return
 }
 const obs=bank.flat().map((m,i)=>m.outcome(...payload[i]))
 phase='offer'
 if(step===255){
   bank.flat().forEach(m=>m.finish())
   process.send({obs,stats},()=>process.disconnect())
 }else process.send({obs})
})
