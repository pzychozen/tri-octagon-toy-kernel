// NGI 18, hindsight only. No updates to the kernel or the Lab replay.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const lab=new URL('../../../notebook/TriOcta_Lab/',import.meta.url)
const {simulate,defaults,readZ,az,dist}=await import(new URL('web/return-flow.js',lab))
const {gatePair}=await import(new URL('web/return-gates.js',lab))
const {signature,compareReturns}=await import(new URL('web/return-identity.js',lab))
const relative=f=>new URL(f,import.meta.url)
const {series}=JSON.parse(readFileSync(new URL('runs/20261224-221506-46baac/result.json',lab)))
const base={mode:'exchange',delay:15,spin:-1,period:12,z:'Z_vec',offset:30,scale:.84,
 reverse:true,shared:false,reader:'relative',payload:'own',width:82,floor:1e-9}
const D=base.delay,N=series.t.length,Q=1<<D
assert.equal(N,5000)
for(const [k,v] of Object.entries(base))assert.equal(defaults[k],v)
// 0 blocked, 1 other-gap contact, 2 same-gap contact.
function archive(origin){
 const s=Array.from({length:N},(_,t)=>{
  const z=readZ(series,t,base)
  const g=gatePair(origin+(t%12)*30,base.scale,base.offset,base.reverse,base.shared)
  const live=z.valid&&!!(g.mask&(z.side===1?2:1))&&dist(z.angle,az(z.j))<=base.width+1e-9
  return {z,live,bit:z.side===1?2:1}
 })
 return s.map(({live,z,bit},t)=>{
  const prev=s[t-D]
  const due=!!prev?.live
  const ok=!!(due&&live&&prev.z.side===-z.side)
  const v=ok?compareReturns(signature(series,t),signature(series,t-D),base.reader,D):null
  const k=[1,-1].map(pole=>{
   if(!ok)return 0
   const j=(prev.z.j+base.spin*pole+3)%3
   return j===z.j?2:dist(z.angle,az(j))<=base.width+1e-9?1:0
  })
  return {t,live,bit,due,k,good:+!!v?.accepted,bad:+!!(v?.valid&&!v.accepted)}
 })
}
// Key = two negative-pole flags + the last D immutable launch bits.
// Newest launch at bit 0 of q. A dark launch consumes a zero bit.
function optimize(events,{objective='max',both=false,compress=true}={}){
 let states=new Map([[0,{value:0,word:0n,total:1n,best:1n}]]),peak=1
 const sign=objective==='min'?-1:1
 for(const {t,bit,live,k,good} of events){
  const relevant=!compress||events[t+D]?.k[0]!==events[t+D]?.k[1]
  const next=new Map(),mark=1n<<BigInt(t)
  for(const [key,s] of states){
   const q=key>>2,end=key&3,contact=k[q>>(D-1)]
   const value=s.value+(contact?(objective==='contact'?1:good):0)
   for(let a=0;a<=(contact===2?1:0);a++){
    const poles=a?end^(both?3:bit):end
    const sent=+(live&&relevant&&!!(poles&bit))
    const to=(((2*q+sent)%Q)<<2)|poles
    let dest=next.get(to)
    if(!dest){
     dest={value,word:a?s.word|mark:s.word,total:s.total,best:s.best}
     next.set(to,dest)
    }else{
     dest.total+=s.total
     if(sign*(value-dest.value)>0){
      dest.value=value;dest.word=a?s.word|mark:s.word;dest.best=s.best
     }else if(value===dest.value)dest.best+=s.best
    }
   }
  }
  peak=Math.max(peak,next.size);states=next
 }
 const a=[...states.values()].sort((x,y)=>sign*(y.value-x.value))
 const value=a[0].value
 return {value,word:a[0].word,peak,count:a.reduce((s,r)=>s+r.total,0n).toString(),
  optima:a.filter(r=>r.value===value).reduce((s,r)=>s+r.best,0n).toString()}
}
// Replay using an explicit list of past departures. A policy sees only
// a simultaneous same-gap encounter and the return's current verdict.
function follow(events,both,rule,word=0n){
 const flight=[],flips=[]
 let upper=1,lower=1,sent=0,due=0,accepted=0,rejected=0,contacts=0,meet=0
 for(const e of events){
  const {t,bit,k,live,good,bad}=e
  const arrival=flight[t-D]
  const outcome=arrival?k[+(arrival<0)]:0
  due+=+!!arrival;assert.equal(!!arrival,e.due)
  if(outcome){contacts++;accepted+=good;rejected+=bad}
  if(outcome===2){
   meet++
   const change=rule==='always'||(rule==='accept'&&good)||(rule==='reject'&&bad)||
    (rule==='oracle'&&!!(word&(1n<<BigInt(t))))
   if(change){
    flips.push(t)
    if(both||bit===2)upper*=-1
    if(both||bit===1)lower*=-1
   }
  }
  if(live){sent++;flight[t]=bit===2?upper:lower}
 }
 if(rule==='oracle')assert.equal(flips.reduce((w,t)=>w|(1n<<BigInt(t)),0n),word)
 return {sent,due,contacts,accepted,rejected,unknown:contacts-accepted-rejected,meet,changes:flips.length,...(rule==='oracle'?{flips}:{})}
}
// Independent backward Bellman pass. Terminal values are zero at all keys.
// Iterate all queue words consistent with the compulsory launch mask.
function backward(events,both,mode){
 const a=new Int16Array(4*Q),b=new Int16Array(4*Q)
 let now=a,next=b
 const masks=[]
 let q=0
 for(const e of events){masks.push(q);q=(q*2+Number(e.live))%Q}
 for(let i=N-1;i>=0;i--){
  const {k,live,bit,good}=events[i],flip=both?3:bit
  let w=masks[i]
  for(;;){
   const contact=k[w>>(D-1)],gain=contact===0?0:mode==='contact'?1:mode==='min'?-good:good
   const send=2*w%Q
   for(let f=0;f<4;f++){
    const keep=next[4*(send+Number(live&&!!(f&bit)))+f]
    const v=f^flip
    now[4*w+f]=gain+(contact===2?Math.max(keep,next[4*(send+Number(live&&!!(v&bit)))+v]):keep)
   }
   if(!w)break
   w=(w-1)&masks[i]
  }
  ;[now,next]=[next,now]
 }
 return (mode==='min'?-next[0]:next[0])||0
}
const results=[]
for(const origin of [0,30]){
 const events=archive(origin)
 const relaxed=events.filter(e=>e.good&&e.k.some(Boolean)).length
 const forced=events.filter(e=>e.good&&e.k.every(Boolean)).length
 for(const both of [false,true]){
  const policies={}
  for(const rule of ['never','always','accept','reject']){
   const a=policies[rule]=follow(events,both,rule)
   if(['never','always'].includes(rule)){
    const r=simulate(series,{...base,origin,flip:rule==='never'?'off':both?'both':'local'}).last
    assert.deepEqual([a.sent,a.due,a.contacts,a.accepted,a.rejected,a.unknown,a.meet,a.changes],
      [r.sent,r.arrived,r.arrived-r.blocked,r.received,r.rejected,r.unknown,r.meet,r.flips])
   }
  }
  const horizon=events.findLast(e=>e.good&&e.k.some(Boolean)).t+1
  const contactMaximum=backward(events,both,'contact')
  for(const objective of ['max','min']){
   const {value,word,...stats}=optimize(events.slice(0,horizon),{objective,both})
   const x=follow(events,both,'oracle',word)
   assert.equal(value,objective==='contact'?x.contacts:x.accepted)
   assert.equal(value,backward(events,both,objective))
   policies[objective]={...x,...stats}
  }
  assert(policies.min.accepted>=forced&&policies.max.accepted<=relaxed)
  const bound=policies.max
  for(const r of Object.values(policies))assert(r.accepted>=policies.min.accepted&&r.accepted<=bound.accepted&&r.contacts<=contactMaximum)
  results.push({origin,both,forced,relaxed,horizon,contactMaximum,policies})
  console.log({origin,both,forced,relaxed,peak:bound.peak,contactMaximum})
  console.table(Object.entries(policies).map(([id,x])=>({id,contacts:x.contacts,accepted:x.accepted,rejected:x.rejected,meet:x.meet,changes:x.changes})))
 }
}
const body=JSON.stringify({base,N,results},null,2)+'\n',file=relative('ceiling.json')
if(process.argv.includes('--check'))assert.equal(readFileSync(file,'utf8').replaceAll('\r','')===body,true)
else writeFileSync(file,body)
