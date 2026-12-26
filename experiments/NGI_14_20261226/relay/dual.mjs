// Two independent live teaching bursts. The only first-lesson objects retained by
// capture and store on the second pass are the SAME seven triads and the receiver law.
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
import {P,rng,TAU,sum} from '../../NGI_13_20261226/common.mjs'
import {bank,assignment,capture,infer,store,observe,angleChange,counter,turn,third,wait} from './receiver.mjs'
const all=[0,1,2,3,4,5,6],inner=[0,1,4,5]
const target=([h,fav,dir])=>(fav-dir+3)%3
const groups=[0,1,2].map(i=>bank.filter(r=>target(r)===i))
assert(groups.every(g=>g.length===64))
function teach(row,f,kind){
 const [h]=row,rec=capture(row,assignment[h],true,f)
 if(f)assert.equal(rec.f,f)
 const r=infer(rec.header,rec.bits)
 assert.equal(r.reason,'ok')
 const write=store(rec.f,r,kind)
 assert(write)
 // log fields and expectations are never used for a write
 return {cells:rec.f,spin:write.spin,step:write.step,counts:r.ticks.join(' '),old:rec.old}
}
function read(f,kind){return [observe(f,kind,null),counter(f)]}
const rows=[]
for(const first of bank){
 const rank=groups[target(first)].indexOf(first)
 for(const group of groups)for(const reverse of [false,true])for(const kind of ['bridge','chart']){
   const second=group[(rank+17)%64]
   assert(first[0]!==second[0])
   const k1=reverse?'counter':kind,k2=reverse?kind:'counter'
   const random=rng(477113+28547*first[0]+397*second[0]+Number(reverse))
   const a=teach(first,null,k1),f=a.cells
   // Two unknown rotations are paired across both reader laws. One before the
   // second lesson, one midway through the independent disconnected evolution.
   const t1=TAU*random(),t2=TAU*random()
   turn(f,t1,all)
   const b=teach(second,f,k2)
   wait(f,2048);turn(f,t2,all);wait(f,2048)
   const [phase,digital]=read(f,kind)
   const [phaseGoal,counterGoal]=reverse?[target(second),target(first)]:[target(first),target(second)]
   assert.equal(digital,counterGoal)
   if(kind==='bridge')assert.equal(phase,phaseGoal)
   const drift=angleChange(f,a.old)
   assert(drift<1e-9)
   const moved=f.map(P.copy)
   turn(moved,third,inner)
   assert(angleChange(moved,a.old)<1e-9)
   const [challenged,still]=read(moved,kind)
   assert.equal(still,digital)
   assert.equal(challenged,(phase+(kind==='bridge'?2:0))%3)
   rows.push({kind,firstRegister:k1,h1:first[0],h2:second[0],counts1:a.counts,counts2:b.counts,
     t1,t2,turns:a.spin+b.spin,step:a.step+b.step,phaseGoal,counterGoal,phase,digital,
     pairOK:+(phase===phaseGoal&&digital===counterGoal),innerOnly:+(challenged===phaseGoal&&still===counterGoal),drift})
 }
}
const path=new URL('dual.csv',import.meta.url),fields=Object.keys(rows[0])
const data=[fields.join(','),...rows.map(r=>fields.map(k=>r[k]).join(','))].join('\n')+'\n'
if(process.env.NGI14_VERIFY)assert.equal(readFileSync(path,'utf8').replaceAll('\r','')===data,true,'dual')
else writeFileSync(path,data)
const summary=[]
for(const kind of ['bridge','chart'])for(const firstRegister of [kind,'counter']){
 const r=rows.filter(x=>x.kind===kind&&x.firstRegister===firstRegister)
 assert.equal(r.length,576)
 const codes=new Set(r.map(x=>3*x.phaseGoal+x.counterGoal))
 assert.equal(codes.size,9)
 for(const q of codes)assert.equal(r.filter(x=>3*x.phaseGoal+x.counterGoal===q).length,64)
 summary.push({kind,firstRegister,n:r.length,ok:sum(r.map(x=>x.pairOK)),innerOnly:sum(r.map(x=>x.innerOnly)),drift:Math.max(...r.map(x=>x.drift))})
}
console.table(summary)
