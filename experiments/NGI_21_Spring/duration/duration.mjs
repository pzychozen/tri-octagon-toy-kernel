// Isolated clock-label protocol. Nothing is returned to the native or 047 state.
import assert from 'node:assert/strict'
import {existsSync,readFileSync,writeFileSync} from 'node:fs'
import {encode,frameTicks,isOpen} from '../../NGI_07_20261225/gate/pulse.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
const local=new URL('../../tri-octagon-toy-kernel/notebook/',import.meta.url)
const book=existsSync(local)?local:new URL('../../../notebook/',import.meta.url)
const web=file=>import(new URL('TriOcta_Lab/web/'+file+'.js',book))
const {preparePair,free}=await web('portal-gate-math')
const {portalPhysics:P,target}=await web('portal-math')
const {gatePair}=await web('return-gates')
const {gate}=await web('inner-gate')
const {frame}=await web('cube-math')
const mesh=JSON.parse(readFileSync(new URL('043_Monster_Cube/geometry.json',book)))
const F=frame({vertices:mesh.shell,faces:mesh.faces})
const M=15,N=frameTicks(4,2),mod=t=>((t%M)+M)%M
assert.equal(N,35)
const threshold=0.0003718742 // NGI 19 calibration, fixed before these trials
function rng(seed){
  let state=seed>>>0
  return ()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state+.5)/4294967296}
}
const u=rng(21007),angle=n=>60*(n+.23)/N
const scales=Array.from({length:M},(_,j)=>encode((Math.PI/2)*j/15,4,2))
const sizes=scales.map((s,j)=>{
  const high=[]
  for(let n=0;n<N;n++){
    const active=isOpen(s,angle(n))
    if(active)high.push(n)
    for(const p of gate(F,s,angle(n)).panels){
      assert.equal(!!p.count,active)
      assert.equal(p.roots,2*p.count)
    }
  }
  assert.deepEqual(high,Array.from({length:2*j+2},(_,k)=>17-j+k))
  return {slot:j,scale:s,first:high[0],last:high.at(-1),count:high.length,fall:high.at(-1)+1}
})
const pool=Array.from({length:64},()=>preparePair({a:'Z',b:'Z',ac:-1,bc:-1},
  [u()*6,u()*6,Math.floor(u()*12),Math.floor(u()*12)]))
// An edge counter. Its inputs are only the local residual, monotonic sample index
// and local 15-slot reading. No start marker, true slot, angle or force flag.
function reader(){
  let count=0,primed=false,finished=false
  return (r,t,slot)=>{
    if(finished)return
    const high=Math.abs(r)>threshold
    if(!primed){
      if(!high)primed=true
      return
    }
    if(high){count++;return}
    if(!count)return
    finished=true
    if(count%2||count<2||count>30)return
    const lag=18+count/2
    return {sender:count/2-1,estimatedStart:t-lag,seenAt:mod(slot-lag),count,decoded:t}
  }
}
const examples=[]
// New delay control. Only the spring coefficient is in flight, never a clock value.
function trial(index,j,k,df,dr,mode='clean',reverse=false,trace=false){
 const [a,b]=pool[index%pool.length].map(P.copy)
 const rand=rng(21021+index*101)
 const start=4+Math.floor(33*rand())
 const slotA=t=>mod(j+t-start+(mode==='slip'&&t>start?1:0))
 const slotB=t=>mod(k+t-start)
 const sigma=mode==='noisy'?1e-4:mode==='loud'?1e-3:1e-9
 const err=()=>sigma*Math.sqrt(-2*Math.log(rand()))*Math.cos(2*Math.PI*rand())
 const innerRead=reader(),outerRead=reader()
 let reply=Infinity,rslot=null,received=null,answer=null
 let pulses=0,reads=0,steps=0
 const transit=[]
 // The initiating clock's timeout is after 35+35+2*14 ticks. The listening
 // clock runs until a complete first edge or timeout, including the silent prefix.
 const end=reverse?start+2*(N+14):85
 for(let t=0;t<end;t++){
    const backwards=t>=reply
    const src=backwards?b:a,dst=backwards?a:b,d=backwards?dr:df
    const n=backwards?t-reply:t-start
    const sent=backwards?rslot:slotA(start)
    const s=mode==='fixed'?.84:scales[sent]
    const active=n>=0&&n<N&&(mode==='passive'?
      gatePair(30+30*n,.84,30,true,false).lower.open:
      isOpen(s,angle(n)))
    const h=dst.h,v=dst.v,ha=a.h,va=a.v
    const on=active&&mode!=='blocked'
    if(!d)link(src,dst,on,'spring')
    else{
      // Delayed coefficient, then identical 042 spring on the current receiver.
      // The open contact has already ended before either legitimate reversal.
      const gain=transit[t]??0
      if(on)transit[t+d]=P.gate(src.h)
      free(src,'Z')
      P.step(dst,0,-.30*(dst.h-target)-.10*(dst.h-target)*gain,.8,'Z')
    }
    pulses+=+on
    const signal=springSignal(h+err(),v+err(),dst.v+err(),dst.z)
    const late=mode==='late'&&t<start+df+sizes[j].first+1
    steps++
    // The initiating side only starts listening after its 35-tick sweep.
    // The reply begins after B's estimate of the 35-tick sweep has elapsed.
    if(reverse&&t>=start+N&&!answer){
      reads++
      // Before the reply there is no reverse spring. Use the actual pre/post
      // motion of A even when B has not started or the first word was lost.
      const observed=backwards?signal:springSignal(ha+err(),va+err(),a.v+err(),a.z)
      answer=outerRead(observed,t,slotA(t))
    }
    if(!backwards&&!received&&!late){
      reads++
      received=innerRead(signal,t,slotB(t))
      if(received&&reverse){
         reply=received.estimatedStart+N
         rslot=slotB(reply)
      }
    }
    if(trace)examples.push({tick:t,slotA:slotA(t),slotB:slotB(t),role:backwards?'B to A':'A to B',active:+active,residual:signal,observed:+(Math.abs(signal)>threshold),decoded:received?.decoded===t?received.sender:answer?.decoded===t?answer.sender:''})
    if((answer&&t>=reply+N-1)||(!reverse&&received&&t>=start+N-1))break
 }
 assert.equal(a.m,0);assert.equal(b.m,0)
 const value=received?mod(received.seenAt-received.sender):null
 const total=answer?answer.estimatedStart-start-N:null
 const estimate=d=>d===null||value===null?null:mod(value-d)
 const solve=d=>!answer||d===null?null:mod(answer.sender-answer.seenAt+d)
 const valid=total!==null&&total>=0&&total<=28
 return {actual:mod(k-j-(mode==='slip'?1:0)),raw:value,calibrated:estimate(df),
   reciprocal:solve(valid&&total%2===0?total/2:null),
   conservative:solve(valid&&(total===0||total===28)?total/2:null),
   pulses,reads,steps,reply:answer?answer.decoded-start+1:0}
}

const summaries=[]
function report(condition,method,rows){
 const L=rows.length
 const n=rows.filter(x=>x[method]===null).length
 const good=rows.filter(x=>x[method]===x.actual).length
 const sum=k=>rows.reduce((s,x)=>s+x[k],0)
 const entry={condition,method,trials:L,correct:good,wrong:L-good-n,decline:n,pairedUpdates:sum('steps'),openTicks:sum('pulses'),measurements:sum('reads'),maxReply:Math.max(...rows.map(x=>x.reply))}
 summaries.push(entry)
 return entry
}
// Full Cartesian product of 15 possible starting positions at both ends.
for(const kind of ['clean','slip','late','blocked','fixed','passive','noisy','loud']){
 const cases=[]
 for(let j=0;j<M;j++)for(let k=0;k<M;k++)
   cases.push(trial(j*15+k,j,k,0,0,kind))
 const result=report(kind,'raw',cases)
 if(kind==='clean')assert.equal(result.correct,225)
 if(kind==='slip')assert.equal(result.wrong,225)
 if(['late','blocked','passive'].includes(kind))assert.equal(result.decline,225)
}
// Exhaustive unknown symmetric delays, all initial display pairs.
const shared=[],different=[],blind=[]
for(let j=0;j<M;j++)for(let k=0;k<M;k++)for(let d=0;d<M;d++){
 const index=j*225+k*15+d
 shared.push(trial(index,j,k,d,d,'clean',true,j===7&&k===13&&d===5))
 blind.push(trial(index,j,k,d,0))
 // All 225 delay pairs, 15 preparations per pair. Draw two independent slots.
 different.push(trial(index+3375,Math.floor(M*u()),Math.floor(M*u()),j,k,'clean',true))
}
assert.equal(report('one-way delay 0..14','raw',blind).correct,225)
assert.equal(report('one-way delay 0..14','calibrated',blind).correct,3375)
assert.equal(report('same delays','reciprocal',shared).correct,3375)
assert.equal(report('different delays','reciprocal',different).wrong,1470)
assert.equal(report('different delays','conservative',different).correct,30)
function emit(stem,rows){
 const path=new URL(stem+'.csv',import.meta.url),columns=Object.keys(rows[0])
 const data=[columns,...rows.map(r=>columns.map(k=>r[k]))].map(row=>row.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(path,data)
 else assert.equal(readFileSync(path,'utf8').replaceAll('\r',''),data)
}
emit('outcomes',summaries);emit('pulse',sizes);emit('witness',examples)
console.table(summaries)
