// Check contacts by spatial axis, using the same Seed 24 as the interactive Lab.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {simulate} from '../web/return-flow.js'
import {makeGrid,gridDefault,createImpacts} from '../web/return-draw.js'
const {series}=JSON.parse(readFileSync(new URL('../runs/20261224-221506-46baac/result.json',import.meta.url)))
const s=simulate(series)
for(const dz of [1.11,.73]){
 const layers=makeGrid({...gridDefault,dz}).layers
 const lookup=new Map(layers.map(l=>[l.id,l]))
 const sim=createImpacts(s,layers)
 const totals={};let first={},deferred,lastEvent=0
 for(let k=0;k<=128;k++){
   const {events,skipped}=sim.at(k)
   deferred=skipped
   for(const e of events.filter(h=>h.number>lastEvent)){
     assert.equal(e.number,++lastEvent)
     const [a,b]=e.ids.map(id=>lookup.get(id))
     const key=['x','y','z'].filter(c=>a[c]!==b[c]).join('')
     first[key]??=e.time
     totals[key]=(totals[key]||0)+1
   }
 }
 console.log({dz,totals,first,deferred,nextFrom19:sim.next(19)?.time})
 // Lock the 128-tick Seed 24 trace separately from the exact contact lemmas.
 assert.deepEqual(totals,dz>1 ? {x:270,y:180} : {x:270,y:180,z:468,xz:24})
 assert.ok(totals.x>0)
 assert.ok(totals.y>0)
 if(dz>1)assert.ok(!totals.z)
 else assert.ok(totals.z>0 && totals.xz>0)
 assert.equal(deferred,0)
}
