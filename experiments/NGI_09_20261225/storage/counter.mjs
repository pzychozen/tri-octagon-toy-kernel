// Counter state versus observable state. Compare equal-epoch free evolution.
import {make,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {writeFileSync,mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
const {abs,max,sign}=Math
const Q=x=>sign(x)*Math.floor(abs(x)*5+.5+1e-12)/5
const scores=new Set([0])
for(const x of scores)for(const y of [-1,1])scores.add(Q((7*x+y)/8))
assert.deepEqual([...scores].sort((a,b)=>a-b),[-.4,-.2,0,.2,.4])
let exact=0,quantized=0
const path=[]
for(let k=1;k<=10;k++){
 exact=(7*exact+1)/8;quantized=Q((7*quantized+1)/8)
 path.push({k,exact,quantized})
}
assert.equal(path.findIndex(r=>r.exact>.6)+1,7)
const rows=startRows(908120,64)
const trials=[]
for(const offset of [1,4,8]){
 const t={offset,n:0,maxZ:0,maxHeight:0,maxVelocity:0,maxCarrier:0}
 for(const row of rows){
   const a=make('fixed',row,.4).pair[0],b=P.copy(a)
   b.counter=(b.counter+offset)%12
   for(let n=0;n<4096;n++){
     free(a,'Z');free(b,'Z')
     t.n++
     assert((b.counter-a.counter+12)%12===offset)
     t.maxZ=max(t.maxZ,abs(a.z-b.z));t.maxHeight=max(t.maxHeight,abs(a.h-b.h));t.maxVelocity=max(t.maxVelocity,abs(a.v-b.v))
     t.maxCarrier=max(t.maxCarrier,abs(P.norm(a)-P.norm(b)))
   }
 }
 assert.equal(t.maxCarrier,0)
 if(offset===1)assert(t.maxZ>.1)
 else assert(t.maxZ<1e-12)
 trials.push(t)
}
console.table(trials)
const folder=process.env.NGI_STORAGE_OUT||'.';mkdirSync(folder,{recursive:true})
writeFileSync(folder+'/counter.json',JSON.stringify({reachable:[...scores],path,trials},null,2)+'\n')
