// Track passive 047 Exchange flights by source/destination letter.
// Arrivals are predictions from queued launch metadata. Only the grader sees f.due.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {read,simulate} from '../../NGI_18_Encounter/observer.mjs'
const dir=process.argv[2],n=15
function emit(name,rows){
 const u=new URL(name+'.csv',import.meta.url),keys=Object.keys(rows[0])
 const text=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(u,text)
 else assert.equal(readFileSync(u,'utf8').replaceAll('\r',''),text)
}
function score(a,b){
 let re=0,im=0
 for(let k=0;k<6;k+=2){
  re+=a[k]*b[k]+a[k+1]*b[k+1]
  im+=a[k]*b[k+1]-a[k+1]*b[k]
 }
 return Math.min(1,re*re+im*im)
}
// Phase-adjusted chord distance avoids subtracting near-equal unit overlaps.
function chord(m,other){
 let dot=0,cross=0
 for(let i=0;i<6;i+=2){
   dot+=m[i]*other[i]+m[i+1]*other[i+1]
   cross+=m[i]*other[i+1]-m[i+1]*other[i]
 }
 const phase=Math.atan2(cross,dot)
 return Math.hypot(...m.map((x,i)=>x*Math.cos(phase)+(i%2?1:-1)*m[i^1]*Math.sin(phase)-other[i]))
}
const bySeed=[],trace=[]
for(const seed of [24,...Array.from({length:128},(_,i)=>15100+i)]){
 const a=read(dir,seed),alt=read(dir,seed===24?3101:seed^1)
 const run=simulate(a.series,{mode:'exchange',delay:n,scale:.84,origin:30,flip:'local'})
 const out=[[],[],[]],inn=[[],[],[]]
 const r={seed,sent:0,due:0,reach:0,accepted:0,queued:0,lastOut:0,lastIn:0,lastBoth:0,lastReach:0,
    maxOut:0,maxIn:0,maxFlying:0,pending:0,wrap12:0,wrap12Route:0,wrap16:0,uncertain:0,uncertainSide:0,uncertainRoute:0,
    reachUncertainRoute:0,receiverNeighbor:0,storedNeighbor:0,tightNeighbor:0,storedOwn:0,stored90:0,storedCopy:0,
    shifted:0,tightShifted:0,wrongTick:0,tightWrongTick:0,near2:0,near2Side:0,near2Route:0,
    near2ReachRoute:0,neighborExact:0,neighborNear:0,neighborMin:1,ownNear:0,quarterNear:0,copyNear:0}
 for(const f of run.frames){
   const t=f.t
   // Read before writing. This tick's new departure is never a candidate.
   const outbound=out.find(q=>q[0]?.t+n===t),inbound=inn.find(q=>q[0]?.t+n===t)
   const pin=outbound?.[0]
   assert.equal(pin,inbound?.[0])
   assert.equal(Boolean(pin),!!f.due)
   if(pin){
     assert.deepEqual([pin.t,pin.side,pin.j,pin.spin,pin.dest],[f.due.t,f.due.side,f.due.j,f.due.spin,f.due.dest])
     r.queued++;r.due++
     const isOut=pin===outbound.at(-1),isIn=pin===inbound.at(-1)
     r.lastOut+=+isOut;r.lastIn+=+isIn;r.lastBoth+=+(isIn&&isOut)
     const route=b=>b.j===pin.j&&b.side===pin.side&&b.spin===pin.spin
     // Causal pressure tests on the unresolved flight set. Earlier deadlines
     // have been serviced. An observer may see only a wrapped phase or a
     // +/-1 tick interval for this arrival. No later departure is consulted.
     const all=out.flat(),wrap=all.filter(q=>(q.t-pin.t)%12===0)
     r.wrap12+=+(wrap.length>1);r.wrap12Route+=+(wrap.filter(route).length>1)
     r.wrap16+=+(all.filter(q=>(q.t-pin.t)%16===0).length>1)
     const near=all.filter(q=>Math.abs(q.t-pin.t)<=1)
     r.uncertain+=+(near.length>1)
     r.uncertainSide+=+(near.filter(q=>q.side===pin.side).length>1)
     const ambiguous=near.filter(route).length>1
     r.uncertainRoute+=+ambiguous
     const near2=all.filter(q=>Math.abs(q.t-pin.t)<=2)
     r.near2+=+(near2.length>1)
     r.near2Side+=+(near2.filter(q=>q.side===pin.side).length>1)
     r.near2Route+=+(near2.filter(route).length>1)
     if(f.inReach){
       r.near2ReachRoute+=+(near2.filter(route).length>1)
       r.reach++;r.lastReach+=+(isIn&&isOut);r.accepted+=+(f.verdict==='received')
       r.reachUncertainRoute+=+ambiguous
       const m=pin.m,returned=f.due.payload,other=alt.omega[pin.t]
       const quarter=returned.map((v,i)=>i%2?returned[i-1]:-returned[i+1])
       const copy=returned.slice(),rotated=returned.slice(2).concat(returned.slice(0,2))
       r.receiverNeighbor+=+(score(a.omega[t],other)>=.99)
       r.storedNeighbor+=+(score(m,other)>=.99)
       r.tightNeighbor+=+(score(m,other)>=1-1e-10)
       const delta=chord(m,other)
       r.ownNear+=+(chord(m,returned)<=1e-10)
       r.quarterNear+=+(chord(m,quarter)<=1e-10)
       r.copyNear+=+(chord(m,copy)<=1e-10)
       r.neighborMin=Math.min(r.neighborMin,delta)
       r.neighborNear+=+(delta<=1e-10)
       r.neighborExact+=+m.every((x,i)=>x===other[i])
       r.storedOwn+=+(score(m,returned)>=1-1e-10)
       r.stored90+=+(score(m,quarter)>=1-1e-10)
       r.storedCopy+=+(score(m,copy)>=1-1e-10)
       r.shifted+=+(score(m,rotated)>=.99);r.tightShifted+=+(score(m,rotated)>=1-1e-10)
       const wrong=a.omega[pin.t===0?1:pin.t-1]
       r.wrongTick+=+(score(m,wrong)>=.99);r.tightWrongTick+=+(score(m,wrong)>=1-1e-10)
     }
     outbound.shift();inbound.shift()
   }
   const o=f.out
   if(o){
     const pin={t,side:o.side,j:o.j,spin:o.spin,dest:(o.j+o.spin+3)%3,m:o.payload.slice()}
     out[o.j].push(pin);inn[pin.dest].push(pin);r.sent++
   }
   const oc=out.map(q=>q.length),ic=inn.map(q=>q.length)
   assert.equal(oc.reduce((x,y)=>x+y),f.flying)
   assert.equal(ic.reduce((x,y)=>x+y),f.flying)
   r.maxOut=Math.max(r.maxOut,...oc);r.maxIn=Math.max(r.maxIn,...ic);r.maxFlying=Math.max(r.maxFlying,f.flying)
   if(seed===24&&t<240)trace.push({t,side:o?.side??0,j:o?.j??-1,spin:o?.spin??0,arrivalSide:pin?-pin.side:0,
      arrivalJ:pin?.dest??-1,launchTick:pin?.t??-1,inReach:+f.inReach,verdict:f.verdict||'none',meeting:+f.meeting,
      upper:f.upper,lower:f.lower,flying:f.flying,outA:oc[0],outB:oc[1],outC:oc[2],inA:ic[0],inB:ic[1],inC:ic[2]})
 }
 r.pending=run.last.flying
 assert.equal(r.sent-r.due,r.pending)
 assert.equal(r.reach,r.storedOwn);assert.equal(r.reach,r.storedCopy);assert.equal(r.reach,r.stored90)
 assert.equal(r.reach,r.ownNear);assert.equal(r.reach,r.quarterNear);assert.equal(r.reach,r.copyNear)
 if(seed===24)emit('seed24',trace)
 bySeed.push(r)
}
emit('by-seed',bySeed)
const total={cohort:'15100–15227'}
for(const key of Object.keys(bySeed[0]).slice(1)){
 const vals=bySeed.slice(1).map(r=>r[key])
 total[key]=key==='neighborMin'?Math.min(...vals):key.startsWith('max')?Math.max(...vals):vals.reduce((x,y)=>x+y)
}
emit('summary',[total])
console.log(bySeed[0],total)
