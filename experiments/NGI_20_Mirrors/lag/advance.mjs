// A causal, rolling two-return phase comparison on NGI 19's quietJoint route.
// Reuses the original 047 reader. Payload substitutions never affect routing.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {loadPair,calendar,replay} from '../../NGI_19_Attention/route.mjs'
import {read} from '../../NGI_18_Encounter/observer.mjs'
const lab=new URL('../../../notebook/TriOcta_Lab/',import.meta.url)
const {compareReturns}=await import(new URL('web/return-identity.js',lab))
const dir=process.argv[2],rad=Math.PI/180
function emit(name,rows){
 const u=new URL(name+'.csv',import.meta.url),keys=Object.keys(rows[0])
 const text=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(u,text)
 else assert.equal(readFileSync(u,'utf8').replaceAll('\r',''),text)
}
// Phase of conjugate(now) dot incoming. Nonzero for all candidates.
function measure(now,m,t){
 let re=0,im=0
 for(let j=0;j<6;j+=2){
   re+=now[j]*m[j]+now[j+1]*m[j+1]
   im+=now[j]*m[j+1]-now[j+1]*m[j]
 }
 const ok=mode=>compareReturns(now,m,mode,15).accepted
 const rel=ok('relative'),valid=rel&&ok('parity')
 return {t,rel,valid,absolute:valid&&ok('bearing'),re,im}
}
function route(seed){
 const p=loadPair(dir,seed)
 let turn=-1
 const {hits}=replay(calendar(p,15,30),'align',-1,true,v=>{
   if(Math.floor(v.t/12)===turn||v.same||!v.high||!v.heard||v.miss<8||v.gapAge<8)return false
   if(Math.floor(v.t%12/2)!==Math.floor(v.t/12)%6)return false
   turn=Math.floor(v.t/12)
   return true
 })
 return {p,hits}
}
function turns(a,b){
 return Math.abs(Math.atan2(a.im*b.re-a.re*b.im,a.re*b.re+a.im*b.im))/rad
}
function change(a,b){return Math.abs(Math.hypot(a.re,a.im)-Math.hypot(b.re,b.im))}
function quantile(arr,p){return arr[Math.ceil(arr.length*p)-1]}
const training=[],amplitude=[]
for(let seed=10100;seed<10228;seed++){
 const {p,hits}=route(seed)
 let prev=null
 for(const t of hits){
   const now=measure(p.own.omega[t],p.own.omega[t-15],t)
   if(prev?.valid&&now.valid&&t-prev.t<=24){
     training.push(turns(now,prev))
     amplitude.push(change(now,prev))
   }
   prev=now
 }
}
training.sort((a,b)=>a-b)
const tol=Math.max(1e-8,quantile(training,.99))
const amplitudeTol=quantile(amplitude.sort((a,b)=>a-b),.99)
const fit={seeds:128,pairs:training.length,p50:quantile(training,.50),p99:quantile(training,.99),max:training.at(-1),degrees:tol,amplitudeTol}
console.log('calibration',fit)
emit('fit',[fit])
// Seeded pseudorandom phase index depends only on arrival tick and calendar.
// All three payload sources see the same phase errors on a given replay.
function jitter(seed,t){
 let x=(Math.imul(seed,5000)+t+1)>>>0
 x=Math.imul(x^(x>>>16),0x7feb352d)
 x=Math.imul(x^(x>>>15),0x846ca68b)
 return ((x^(x>>>16))>>>0)*2*Math.PI/2**32
}
function shift(v,phase){
 const a=Math.cos(phase),b=Math.sin(phase)
 return v.map((x,i)=>a*x+(i%2?1:-1)*b*v[i^1])
}
// A pair consists of the CURRENT return and the previous arrival, even if the
// previous arrival failed either screen. The baseline tests the same two.
function test(seed,source,reference,stream){
 const r={seed,source,reference,contacts:stream.length,relative:0,valid:0,absolute:0,
  pairs:0,eligible:0,candidate:0,lag:0,oneDegree:0,fiveDegrees:0,anyAgeCandidate:0,anyAgeLag:0,
  firstPass:0,stalePass:0,priorFailed:0,sumCandidateAge:0,sumAcceptedAge:0,
  windows:0,useful:0,baselineHits:0,detected:0,sumFirstDelay:0,magnitude:0,both:0,loose:0}
 let prev=null
 const eligible=[],accepted=[]
 for(const x of stream){
   const pair=!!prev&&x.t-prev.t<=24
   const ready=!!prev?.valid&&x.valid
   const accept=ready&&turns(x,prev)<=tol
   eligible.push(pair&&ready)
   accepted.push(pair&&accept)
   r.relative+=+x.rel;r.valid+=+x.valid;r.absolute+=+x.absolute
   r.pairs+=+!!prev;r.eligible+=+pair
   r.anyAgeCandidate+=+ready;r.anyAgeLag+=+accept
   if(x.valid){
     if(!prev)r.firstPass++
     else if(!pair)r.stalePass++
     else if(!prev.valid)r.priorFailed++
     else {
       r.candidate++;r.sumCandidateAge+=x.t-prev.t
       if(accept){r.lag++;r.sumAcceptedAge+=x.t-prev.t}
       const magnitude=change(x,prev)<=amplitudeTol
       r.magnitude+=+magnitude;r.both+=+(magnitude&&accept)
       r.loose+=+(turns(x,prev)<=.0001)
       r.oneDegree+=+(turns(x,prev)<=1)
       r.fiveDegrees+=+(turns(x,prev)<=5)
     }
   }
   prev=x
 }
 assert.equal(r.valid,r.firstPass+r.stalePass+r.priorFailed+r.candidate)
 // Diagnostic only. In every four-contact window reset the previous observation
 // and score pairs starting INSIDE the window. All slots are read on all arms.
 for(let i=0;i+3<stream.length;i++){
   r.windows++
   if(stream.slice(i,i+4).some(x=>x.valid))r.useful++
   if(eligible.slice(i+1,i+4).some(Boolean))r.baselineHits++
   const first=accepted.slice(i+1,i+4).indexOf(true)
   if(first!==-1){r.detected++;r.sumFirstDelay+=stream[i+1+first].t-stream[i].t}
 }
 return {r,accepted}
}
const rows=[],waits=[]
for(let seed=14100;seed<14228;seed++){
 const {p,hits}=route(seed)
 const offset47=read(dir,14100+(seed-14100+47)%128)
 for(const [source,sender] of Object.entries({own:p.own,neighbor:p.other,offset47})){
   let base
   for(const ref of ['zero','common90','drift0.1','independent','jitter1e-5']){
     const stream=hits.map(t=>{
       const phi=ref==='zero'?0:ref==='common90'?Math.PI/2:ref==='drift0.1'?Math.PI/2+.1*t*rad:
         ref==='jitter1e-5'?Math.PI/2+1e-5*rad*(jitter(seed,t)/Math.PI-1):jitter(seed,t)
       return measure(p.own.omega[t],shift(sender.omega[t-15],phi),t)
     })
     const result=test(seed,source,ref,stream)
     if(ref==='zero')base=result
     if(ref==='common90')assert.deepEqual(result.accepted,base.accepted)
     for(const k of ['candidate','relative','valid'])assert.equal(result.r[k],base.r[k])
     if(source==='own'&&ref==='zero')for(let i=1;i<stream.length;i++)
       if(stream[i-1].valid&&stream[i].valid)waits.push(stream[i].t-stream[i-1].t)
     rows.push(result.r)
   }
 }
}
emit('by-seed',rows)
const summary={}
for(const {seed,source,reference,...row} of rows){
 const key=source+'-'+reference
 const target=summary[key]??={source,reference,seeds:0,active:0,passSeeds:0}
 target.seeds++;target.active+=+(row.contacts>0);target.passSeeds+=+(row.lag>0)
 for(const [k,v] of Object.entries(row))target[k]=(target[k]||0)+v
}
const controls=[[12944,12944],[40761,2846],[34266,3719]]
for(const [i,source] of ['own','neighbor','offset47'].entries()){
 const a=summary[source+'-zero']
 assert.deepEqual([a.contacts,a.relative,a.absolute],[76059,...controls[i]])
}
waits.sort((a,b)=>a-b)
console.log('eligible shape+parity pair delays before expiry',waits.length,quantile(waits,.5),quantile(waits,.9),Math.max(...waits))
emit('summary',Object.values(summary))
console.table(Object.values(summary),['source','reference','candidate','lag','magnitude','both','loose','oneDegree'])
