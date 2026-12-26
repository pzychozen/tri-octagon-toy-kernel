// Bridge control. A bound on differential slip is an external assumption.
// Test the raw decision and a guarded read against the same post-wait cell errors.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {bank,assignment,capture,infer,store,angleChange,bridge,turn,third,wait} from './receiver.mjs'
import {P} from '../../NGI_13_20261226/common.mjs'
const totals=new Map()
for(const row of bank){
 const a=capture(row,assignment[row[0]],true)
 const r=infer(a.header,a.bits)
 assert.equal(r.reason,'ok')
 assert(store(a.f,r,'bridge'))
 wait(a.f,4096)
 assert.equal(bridge(a.f),r.k)
 // Check that unresolved inputs cannot overwrite a previous selection.
 for(const mode of ['tie','empty']){
   const f=a.f.map(P.copy)
   if(mode==='tie')turn(f,third/2-P.angle(f[3])+P.angle(f[1]))
   else {f[1].x.fill(0);f[1].y.fill(0)}
   const old=JSON.stringify(f)
   assert.equal(bridge(f),-1)
   assert.equal(store(f,r,'bridge'),null)
   assert.equal(JSON.stringify(f),old)
 }
 for(const bound of [0,1,5,10,30,59,120])for(const sign of [-1,1]){
   const f=a.f.map(P.copy),theta=bound*Math.PI/180
   turn(f,sign*theta)
   const k=bridge(f),checked=bridge(f,theta)
   assert(checked<0||checked===r.k)
   const m=totals.get(bound)??{bound,n:0,rawRight:0,rawWrong:0,rawAbstain:0,safeRight:0,safeAbstain:0,maxOldError:0}
   m.n++;m.rawRight+=+(k===r.k);m.rawWrong+=+(k>=0&&k!==r.k);m.rawAbstain+=+(k<0)
   m.safeRight+=+(checked===r.k);m.safeAbstain+=+(checked<0)
   m.maxOldError=Math.max(m.maxOldError,angleChange(f,a.old))
   totals.set(bound,m)
 }
}
const rows=[...totals.values()],keys=Object.keys(rows[0])
const file=new URL('precision.csv',import.meta.url)
const out=[keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(','))].join('\n')+'\n'
if(process.env.NGI14_VERIFY)assert.equal(readFileSync(file,'utf8').replaceAll('\r','')===out,true,'precision')
else writeFileSync(file,out)
console.table(rows)
