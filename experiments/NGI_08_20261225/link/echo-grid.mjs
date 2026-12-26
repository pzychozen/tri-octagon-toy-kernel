// Cross finite alias tests against off-design disturbances on the live 042 spring.
// Each row in a lookup table is one six-window transmission measured on a pair;
// the two directions are then crossed algebraically. This does not simulate a
// continuously changing pair through the Cartesian product of every offset.
import {send} from './radio.mjs'
import {make,startRows,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const [from,to]=startRows(90261,2).map(r=>{const m=make('fixed',r,.451);advance(m,4096);return m.pair})
const rows=[]
for(const [name,extra] of [['cyclic',{}],['fivePlus',{period:.05}],['fiveMinus',{period:-.05}],['oneCount',{bad:true}],
 ['oneLost',{bad:true,erase:3}],['noise',{noise:2e-10}],['marker',{sync:true,window:32,period:-.05,bad:true,erase:3}]]){
 const observed=Array.from({length:625},(_,j)=>Array.from({length:6},(_,i)=>
  send(from,to,j,{...extra,shift:i,seed:1+177*j+i}).word))
 for(const [a,b] of [[1,0],[106,318]]){
   const E=j=>(a*j+b)%625
   let correct=0,wrong=0,first=null
   for(let j=0;j<625;j++)for(let i=0;i<6;i++){
     const y=observed[j][i];if(y===null)continue
     for(let q=0;q<6;q++)if(observed[E(y)][q]===E(j)){
       if(y===j)correct++
       else {wrong++;first??={j,i,y,q,back:E(j)}}
     }
   }
   rows.push({name,a,b,correct,wrong,declined:22500-correct-wrong,first})
 }
}
assert.equal(rows[0].wrong,3148)
assert.equal(rows[1].wrong,0)
assert.equal(rows.at(-1).correct,22500)
console.table(rows)
writeFileSync('echo-grid.json',JSON.stringify(rows,null,2)+'\n')
