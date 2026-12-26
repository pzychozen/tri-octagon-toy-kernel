// Full transit slider, all three distinct endpoint classes. No tuning of the classifier.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {simulate} from '../web/return-flow.js'
const url=name=>new URL(name,import.meta.url)
const {series}=JSON.parse(readFileSync(url('../runs/20261224-221506-46baac/result.json')))
const reached=s=>s.last.arrived-s.last.blocked
const rows=['origin,delay,spin,rule,sent,redirected,upper_flips,lower_flips,fixed_eligible,eligible,gained,lost,fixed_accepted,accepted']
for(const origin of [0,30])for(const spin of [-1,0,1])for(let delay=1;delay<=120;delay++){
 const fixed=simulate(series,{origin,delay,spin,flip:'off'})
 for(const flip of ['local','both']){
   const a=simulate(series,{origin,delay,spin,flip})
   if(origin===0){
     for(const v of a.frames){
       if(v.Z.valid&&(v.Z.side>0?v.g.upper.open:v.g.lower.open))
          assert.equal(v.t%4,v.Z.side>0?0:3)
     }
   }
   let changed=0,up=0,lo=0,gained=0,lost=0
   for(const f of a.frames){
     const old=fixed.frames[f.t]
     assert.equal(!!f.out,!!old.out)
     if(f.out?.dest!==old.out?.dest)changed++
     if(f.flip){if(f.out.side>0)up++;else lo++}
     if(f.inReach&&!old.inReach)gained++
     if(!f.inReach&&old.inReach)lost++
     if(f.inReach&&old.inReach)assert.equal(f.verdict,old.verdict)
   }
   assert.equal(reached(a)-reached(fixed),gained-lost)
   if(delay%2===0)assert.equal(reached(a)+reached(fixed),0)
   if(!spin)assert.equal(changed,0)
   if(!origin&&flip==='local')assert.equal(gained+lost,0)
   rows.push([origin,delay,spin,flip,a.last.sent,changed,up,lo,reached(fixed),reached(a),gained,lost,fixed.last.received,a.last.received].join(','))
 }
}
const dest=url('../../047_Torus_Return/delays.csv'),out=rows.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(dest,out)
else assert.equal(readFileSync(dest,'utf8').replaceAll('\r',''),out)
console.log(rows.length-1,'paired comparisons passed. Flip columns count the end of the meeting.')
