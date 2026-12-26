// Two 120-tick blocks. Only a lower observer can choose. No kernel changes.
import {read,simulate,readZ,defaults,dist,az} from '../../NGI_18_Encounter/observer.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const extra=process.argv.includes('--extra')
const variant=process.argv[3]||'step',folder=process.argv[2],B=120,W=48,P=variant==='pulse'?.5:.25,R=16,N=128
assert(['step','pulse'].includes(variant))
const A=(n,f)=>Array.from({length:n},(_,i)=>f(i))
function prep(seed,s){
 const {series}=read(folder,seed),pin=new Int8Array(5000).fill(-1),reach=new Int8Array(5000)
 if(seed%1000===100)assert.deepEqual(simulate(series,{origin:30},12).frames.map(f=>f.g.mask),[1,2,1,2,1,2,1,2,1,2,1,2])
 for(let t=0;t<5000;t++){
  const z=readZ(series,t,defaults)
  if(!z.valid||z.side!==2*s-1)continue
  pin[t]=z.j
  for(let j=0;j<3;j++)if(dist(z.angle,az(j))<=defaults.width+1e-9)reach[t]|=1<<j
  assert(reach[t]&(1<<z.j))
 }
 return {pin,reach,seed}
}
function stream(key){
 let n=key
 return ()=>{n=(Math.imul(n,1664525)+1013904223)>>>0;return n>>>31}
}
const assignment=stream(242415),swap=stream(244265),strictSwap=stream(2889)
const blank=()=>({contacts:0,proofs:0,effects:0,early:0})
const buf=()=>new Int8Array(B*2).fill(-1)
// Reset routing state and flights at each trial. Preserve native sample dates.
function begin(L,U,base,D,gate){
 return {L,U,base,D,gate,k:buf(),u:buf(),turned:new Uint8Array(B*2),s:1,p:1,q:0,age:0}
}
function clone(x){
 return {...x,k:x.k.slice(),u:x.u.slice(),turned:x.turned.slice()}
}
// Upper gate flips every 12 ticks; both lower actions have the same number
// of time slots in the settled 72-tick scoring period, before Z and routing.
function run(x,block,move,trace=null){
 const {L,U,base,D,k,u,turned}=x,h=blank()
 let {s,p,q,age}=x
 for(let i=0;i<B;i++){
  const t=block*B+i,j=base+t,a=L.pin[j],b=U.pin[j]
  const shift=variant==='pulse'&&i>=12?0:move
  const lower=a>=0&&(t&1)===(x.gate^shift)
  const upper=b>=0&&((t+Math.floor(t/12))&1)===1
  const src=u[t-D]??-1,incoming=k[t-D]??-1
  const d=lower&&src>=0&&(L.reach[j]&(1<<src))?src:-1
  if(lower){
   if(d===a)s=-s
   k[t]=(a-s+3)%3
  }
  if(upper){
   // A matching pin always lies inside the 82-degree reach.
   if(incoming===b){p=-p;turned[t]=1}
   u[t]=(b-p+3)%3
  }
  const target=k[t-2*D]??-1
  // Local certificate requires only previous target and present arrival.
  if(t-age>2)q=0
  let confirmed=-1
  if(target>=0){
   if(d<0)q=0
   else if(target!==d){
    const now=(d-target+3)%3===1?1:-1
    if(q&&q!==now)confirmed=age
    q=now;age=t
   }
  }
  if(confirmed>=0)assert.equal(turned[confirmed-D],1)
  if(trace)trace.push({lower:L.seed,upper:U.seed,delay:D,t:j,stage:block?move?'pulse':'hold':'past',
   shifted:shift,eligible:+lower,launch:k[t],heard:d,oldTarget:target,confirmedReturn:confirmed<0?-1:base+confirmed,
   scored:+(i>=W),gradeLower:s,gradeUpper:p,gradeTurn:turned[t],gradeEffect:+(d>=0&&!!turned[t-D])})
  if(i<W)h.early+=+(d>=0)
  if(i>=W){
   h.contacts+=+(d>=0)
   h.proofs+=+(confirmed>=t-i+W)
   // Grading only. Each arrival with an intermediate reversal must be
   // caused by a lower launch 2D ticks earlier in the same block.
   if(d>=0&&turned[t-D])h.effects++
  }
 }
 Object.assign(x,{s,p,q,age})
 assert(h.proofs<=h.effects)
 return h
}
const maps={},fitted=[]
const availability=(on,off)=>on===off?'equal':on>off?'open':'closed'
const bin=c=>!c?'quiet':c<=3?'few':'many'
const feature=(action,z,c,v)=>[z,bin(c),['contactOnly','retrained'].includes(action)?'any':+v].join('.')
const learners=['full','contactOnly','contactWithProof','unpriced','retrained']
function train(z,c,v,a,r){
 for(const m of learners){
  const key=feature(m,z,c,v)
  const row=(maps[m][key]??=A(2,()=>({n:0,sum:0})))[a]
  row.n++
  row.sum+=(m.startsWith('contact')?r.contacts:r.proofs)-(m==='unpriced'?0:a*P)
 }
}
function learned(m,z,c,v){
 const f=maps[m][feature(m,z,c,v)]
 return +(!!f&&f.every(r=>r.n>=20)&&f[1].sum*f[0].n>f[0].sum*f[1].n)
}
const policies=['full','masked','shuffle','exchange','contactOnly','contactWithProof','unpriced','retrained','silence','hold','switch']
function actions(z,c,v,shuffled,opposite){
 const f=(flag,m='full')=>learned(m,z,c,flag)
 return [f(v),f(false),f(shuffled),f(opposite),f(v,'contactOnly'),f(v,'contactWithProof'),f(v,'unpriced'),f(v,'retrained'),+!c,0,1]
}
const stats=new Map()
function tally(label,h,shuffled=h.ver,opposite=h.ver){
 const aa=actions(h.z,h.contacts,h.ver,shuffled,opposite)
 for(let i=0;i<policies.length;i++){
  const policy=policies[i],id=[label,h.seed,h.D,policy].join('.')
  if(!stats.has(id))stats.set(id,{label,seed:h.seed,D:h.D,policy,n:0,contacts:0,proofs:0,effects:0,shifts:0,net:0,changed:0,fullBetter:0,fullWorse:0,fullAdvantage:0})
  const row=stats.get(id),a=aa[i],r=h.rewards[a],net=r.effects-a*P,delta=h.rewards[aa[0]].effects-aa[0]*P-net
  row.n++;row.contacts+=r.contacts;row.proofs+=r.proofs;row.effects+=r.effects;row.shifts+=a*P/.25;row.net+=net
  row.changed+=+(a!==aa[0]);row.fullBetter+=+(delta>0);row.fullWorse+=+(delta<0);row.fullAdvantage+=delta
 }
}
const pairLog=[]
function match(group,strict=false){
 const chambers=new Map()
 for(const h of group){
  const bucket=strict?h.contacts+'.'+h.early:h.contacts
  if(!chambers.has(bucket))chambers.set(bucket,[[],[]])
  chambers.get(bucket)[+(h.effects>0)].push(h)
 }
 if(!strict){
  // Shuffle within observations, without using the actual reversal class.
  for(const key of chambers.keys()){
   const rows=group.filter(h=>h.contacts===key),flags=rows.map(h=>h.ver)
   for(let i=flags.length-1;i>0;i--){
    const j=Math.floor(rand()*(i+1))
    ;[flags[i],flags[j]]=[flags[j],flags[i]]
   }
   for(let i=0;i<rows.length;i++)tally('all',rows[i],flags[i],rows[rows.length-1-i].ver)
  }
 }
 for(const [absent,present] of chambers.values())for(let i=0;i<Math.min(absent.length,present.length);i++){
  const a=absent[i],b=present[i],s=strict?strictSwap():swap()
  assert(a.seed===b.seed&&a.base===b.base&&a.D===b.D&&a.gate===b.gate&&a.contacts===b.contacts&&a.upper!==b.upper)
  for(const [h,j] of [[a,b],[b,a]]){
   tally(strict?'strict':'matched',h,s?j.ver:h.ver,j.ver)
   if(!strict&&b.ver)tally('distinguished',h,s?j.ver:h.ver,j.ver)
  }
  const x=learned('full',a.z,a.contacts,a.ver),y=learned('full',b.z,b.contacts,b.ver)
  pairLog.push({strict:+strict,seed:a.seed,D:a.D,base:a.base,gate:a.gate,z:a.z,contacts:a.contacts,earlyA:a.early,earlyB:b.early,absent:a.upper,present:b.upper,effects:b.effects,
   proofs:b.proofs,swap:s,choiceAbsent:x,choicePresent:y,stayAbsent:a.rewards[0].effects,moveAbsent:a.rewards[1].effects,
   stayPresent:b.rewards[0].effects,movePresent:b.rewards[1].effects})
 }
}
let trainN=0,shuffleState=28342
function rand(){
 shuffleState=(Math.imul(shuffleState,1664525)+1013904223)>>>0
 return shuffleState/4294967296
}
function study(baseSeed,delays,fit){
 const U=A(N,i=>prep(baseSeed+i+10000,1))
 for(let i=0;i<N;i++){
  const L=prep(baseSeed+i,0)
  for(const D of delays)for(let base=0;base+2*B<=5000;base+=2*B)for(const gate of [0,1]){
   let on=0,off=0
   for(let t=W;t<B;t++)if(L.pin[base+t]>=0){if((t&1)===gate)on++;else off++}
   const z=availability(on,off),rows=[]
   for(let v=!fit&&extra?R:0;v<(!fit&&extra?3*R:R);v++){
    const other=U[(i+v*29)%N]
    if(!fit&&extra&&other.seed===65108)continue
    const x=begin(L,other,base,D,gate),h=run(x,0,0),ver=h.proofs>0
    if(fit){
     const a=assignment(),r=run(x,1,a)
     train(z,h.contacts,ver,a,{contacts:r.contacts,proofs:r.proofs});trainN++
    }else{
     const rewards=[run(clone(x),1,0),run(x,1,1)]
     rows.push({...h,D,base,gate,seed:L.seed,upper:other.seed,z,ver,rewards})
    }
   }
   if(!fit){match(rows);match(rows,true)}
  }
 }
}
for(const m of learners)maps[m]={}
study(15100,[15],true)
for(const m of learners)for(const [k,cells] of Object.entries(maps[m])){
 const [a,b]=cells
 fitted.push({model:m,key:k,stay:a.n,move:b.n,staySum:a.sum,moveSum:b.sum,choice:+(a.n>=20&&b.n>=20&&b.sum*a.n>a.sum*b.n)})
}
study(55100,[16,17,18,19,20],false)
const example=[]
if(extra)for(const remote of [65126,65138]){
 const x=begin(prep(55205,0),prep(remote,1),240,20,0),past=run(x,0,0,example)
 const keep=run(clone(x),1,0,example),pulse=run(x,1,1,example)
 assert.deepEqual([past.early,past.contacts,past.effects,past.proofs,keep.effects,pulse.effects],
  remote===65126?[3,8,0,0,0,12]:[3,8,4,1,12,8])
}
const totals=new Map()
for(const r of stats.values())for(const D of ['all',r.D]){
 const id=[r.label,D,r.policy].join('.')
 if(!totals.has(id))totals.set(id,{label:r.label,D,policy:r.policy})
 const target=totals.get(id)
 for(const k of Object.keys(r).slice(4))target[k]=(target[k]||0)+r[k]
}
for(const [file,data] of Object.entries({maps:fitted,results:[...totals.values()],matches:pairLog,by_seed:[...stats.values()],...(extra?{example}:{})})){
 const body=[Object.keys(data[0]),...data.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
 const path=new URL((extra?'extra_':'')+(variant==='pulse'?'pulse_':'')+file+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(path,body)
 else assert(readFileSync(path,'utf8').replaceAll('\r\n','\n')===body,'mismatch '+file)
}
console.log(trainN,'training choices,',pairLog.length,'matched pairs')
