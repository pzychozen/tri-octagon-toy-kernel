import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {total} from './lower.mjs'
function rows(name){
 const [h,...lines]=readFileSync(new URL(name+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
 return lines.map(l=>{
   const cols=l.split(',')
   assert.equal(cols.length,h.split(',').length)
   return Object.fromEntries(h.split(',').map((k,i)=>[k,isNaN(+cols[i])?cols[i]:+cols[i]]))
 })
}
const audit=rows('audit'),pin=rows('lower'),combined=rows('combined')
const index=new Map(audit.map(x=>[[x.seed,x.mode,x.deadline].join(),x]))
assert.equal(index.size,384*9)
let checked=0
function match(r,mode){
 const ref=index.get([r.seed,mode,r.limit].join())
 for(const k of ['seen','exits','wrong','flips','holds'])assert.equal(r[k],ref[k],k)
 assert.equal(ref.wrong+ref.badEvent,0)
 checked++
}
pin.filter(r=>r.lowerStart==='unknown').forEach(x=>match(x,'pins'))
combined.filter(r=>['calibrated','accepted'].includes(r.mode)).forEach(x=>match(x,x.mode))
assert.equal(checked,256*9)
for(const row of audit){
 assert.equal(row.wrong+row.badEvent,0)
 assert(row.exits<=row.seen&&row.flips<=row.actualFlips)
 for(const prev of [0,2]){
    if(prev>=row.deadline)continue
    const a=index.get([row.seed,row.mode,prev].join())
    for(const k of ['exits','flips','holds'])assert(a[k]<=row[k])
 }
 const best=index.get([row.seed,'calibrated',row.deadline].join())
 for(const k of ['exits','flips','holds'])assert(best[k]>=row[k])
}
const scores=rows('tests')
for(const r of scores){
 const cohort=audit.filter(a=>(a.seed>=35100)===(r.cohort==='fresh')&&r.mode===a.mode&&r.deadline===a.deadline)
 const sums=total(cohort)
 for(const k of ['seen','exits','wrong','actualFlips','flips','holds','badEvent'])assert.equal(r[k],sums[k])
}
const witnesses=rows('examples')
for(const {t,exit,change,gradeExit,gradeTurn} of witnesses){
 if(exit>=0)assert.equal(exit,gradeExit)
 if(change>=0)assert.equal(change,gradeTurn)
}
const q=witnesses.filter(r=>r.t===914&&r.mode==='calibrated'&&r.deadline===14)[0]
assert.deepEqual([q.exit,q.change,q.cone],[1,0,-1])
const timing=rows('jitter/summary').filter(x=>x.seed===0)
for(const x of timing.filter(v=>v.arm.includes('travelRelax')))assert.deepEqual([x.released,x.finalWrongSource,x.contradictions],[75916,0,0])
console.log(checked,'matched per-seed results between the two sign observers,',audit.length,'checked original and fresh rows,',witnesses.length,'examples.')
