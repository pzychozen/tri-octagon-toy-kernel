// NGI 26 · three ternary counter differences, three marks and one sign.
// The unmodified NGI 25 interpretation of digit 2 is an invalid register.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {scene,pair,episode,full,knock,mod,N,hit,blank} from '../../NGI_25_Doubt/pilot/decide.mjs'
import {assign,inspect} from '../../NGI_25_Doubt/pins/store.mjs'
import {counter,prepare,faces,read,audit,rollback} from '../../NGI_15_20261226/guard/prepare.mjs'
import {wait} from '../../NGI_14_20261226/relay/receiver.mjs'
const file=name=>new URL(name+'.csv',import.meta.url)
const load=name=>readFileSync(file(name),'utf8').replaceAll('\r','')
function save(name,rows){
 const text=[Object.keys(rows[0]),...rows.map(Object.values)].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file(name),text)
 else assert(load(name)===text,'Changed '+name)
}
const groups=[[0],[5],[2,3,6]]
const raw=f=>groups.map(([i])=>counter(f,i,1))
function encode(mask,pole){
 const a=1-(mask&1),b=1-((mask>>1)&1),c=1-(mask>>2)
 return pole>0?[a,b,c]:a===b?[2,b,c]:[a,2,c]
}
function decode([a,b,c]){
 if(c===2||(a===2&&b===2))return null
 const p=a===2||b===2?-1:1
 if(a===2)a=b
 else if(b===2)b=1-a
 return {mask:7-(a+2*b+4*c),pole:p}
}
function put(f,mask,pole){
 const want=encode(mask,pole),have=raw(f)
 let cost=0
 for(let i=0;i<3;i++)if(want[i]!==have[i]){
    const step=4*mod(want[i]-have[i])
    for(const k of groups[i]){f[k].counter=(f[k].counter+step)%12;cost++}
 }
 assert.deepEqual(raw(f),want)
 assert.equal(inspect(f),pole<0?-1:mask)
 return cost
}
const dictionary=[],allWords=[],faults=[]
for(let m=0;m<=7;m++)for(const p of [1,-1]){
 const f=Array.from({length:7},()=>({counter:0}))
 assign(f,m);put(f,m,p)
 const code=raw(f);assert.deepEqual(decode(code),{mask:m,pole:p})
 assert.equal(put(f,m,-p),1)
 assert.equal(put(f,m,p),1)
 for(const group of [0,1,2])for(const amount of [1,2]){
   const shifted=code.slice();shifted[group]=mod(shifted[group]+amount)
   const x=decode(shifted)
   faults.push({mask:m,pole:p,group,advance:4*amount,raw:shifted.join(''),declined:+!x,maskOnly:+(!!x&&x.mask!==m&&x.pole===p),
      poleOnly:+(!!x&&x.mask===m&&x.pole!==p),both:+(!!x&&x.mask!==m&&x.pole!==p)})
 }
 dictionary.push({mask:m,pole:p,a:code[0],b:code[1],c:code[2],legacy:inspect(f)})
 allWords.push(code.join(''))
}
assert.equal(new Set(allWords).size,16)
save('dictionary',dictionary);save('faults',faults)
console.log('96 coordinated slips',Object.fromEntries(['declined','maskOnly','poleOnly','both'].map(k=>[k,faults.reduce((a,r)=>a+r[k],0)])))
const dir=process.argv[3],checks=[],traces=[],swaps=[],durability=[]
const link=(e,t)=>t>=0&&t<N&&(e.flags[t]^e.mode)
const words=(e,t)=>[36,38,40].reduce((w,d,i)=>w|(+(t>=d&&e.L.pin[t-d]>=0)<<i),0)
function makeCase(seed,D,b,mode,calendar='free'){
 const e={...scene(pair(seed,dir),seed,D,b,calendar),mode}
 e.original=episode(e,2,full)
 return e
}
function state(h,layout){
 const a=prepare(h,layout),baseWord=read(a.f)
 const snapshots=new Map()
 for(const length of [N,N+4096]){
    const z=structuredClone(a.f);wait(z,length);snapshots.set(length,z)
 }
 const ref=structuredClone(a.s)
 wait(faces(ref),N+4096)
 rollback(ref,a.g,layout,a.old)
 snapshots.set(-1,faces(ref))
 return {h,layout,a,snapshots,baseWord}
}
function branch(e,extra,edit,force=null,carrier=null,keepTrace=false){
 const {D,L,b,mode,seed}=e
 const donor={...e.original,tape:e.original.tape.slice()}
 if(edit){
   assert.equal(seed,115100);assert.equal(donor.tape[1273],0)
   assert.equal(link(e,1273),0);donor.tape[1273]=2
 }
 const s=carrier?structuredClone(carrier.a.s):null,f=carrier?faces(s):null
 const outcome=Object.fromEntries(['send','heard','pin','mask','pole','aim','last','age','effects','upper','letter','hit','history'].map(key=>[key,new Int32Array(N).fill(-1)]))
 const tape=blank(),input=blank(),act=new Int8Array(N)
 for(let m=0;m<D;m++)if(e.Uexit[m]>=0)tape[m]=mod(e.Uexit[m]-1)
 let reference=f?undefined:{mask:7,pole:1},expenses=0,init=0
 if(f)init=assign(f,7)
 let elapsed=0,archive=0,armed=extra,paid=-1e6,last=-1e6,offer=-1,empty=-1,q=1,score=0,flips=0,writes=0
 let maxDelta=0,maxGap=0
 const verify=(t,undo=false)=>{
   const {g,old}=carrier.a
   const check=undo?rollback(s,g,carrier.layout,old):audit(s,g,carrier.layout,old)
   assert.deepEqual(read(f),carrier.baseWord)
   maxGap=Math.max(maxGap,check.gap)
   if(carrier.snapshots.has(t))for(let i=0;i<7;i++){
     const a=f[i],z=carrier.snapshots.get(t)[i]
     assert.equal(a.counter%4,z.counter%4)
     maxDelta=Math.max(maxDelta,...['v','h','z','m'].map(k=>Math.abs(a[k]-z[k])),
       ...a.x.map((v,k)=>Math.abs(v-z.x[k])),...a.y.map((v,k)=>Math.abs(v-z.y[k])))
   }
   return check.map??0
 }
 for(let t=b;t<N;t+=2){
   // Local endpoint. Only current lower eligibility and heard letter enter.
   if(f){wait(f,t-elapsed);elapsed=t}
   const j=L.pin[t],d=input[t]=hit(L,t,t<D?-1:tape[t-D])
   const current=f?decode(raw(f)):reference
   let {mask,pole}=current
   if(d>=0){
     if(d===j){pole=-pole;flips++}
     last=t
     if(f)mask&=archive>>>17
     else mask&=words(e,t)
     if(!mask&&empty<0)empty=t
   }
   if(force&&t===force.tick)pole=force.sign
   if(f){
     if(mask!==current.mask||pole!==current.pole){
       const n=put(f,mask,pole)
       if(mask===current.mask)assert.equal(n,1)
       expenses+=n;writes++
     }
     ;({mask,pole}=decode(raw(f)))
     if([463,757,783,823,1063,1293,1723].includes(t))verify(t)
   }else reference={mask,pole}
   archive=(archive<<1|+(j>=0))&0xfffff
   const dest=j<0?-1:mod(j-pole)
   if(j>=0){
     if(t-last<=24)act[t]=1
     else if(t-paid>=48){
       if(!mask&&offer<0)offer=t
       if(mask||armed){act[t]=1;paid=t;if(!mask)armed=false}
     }
   }
   // Remote and grader-only data. These are never given to the local endpoint.
   const m=t+D,z=m+D
   if(m<N){
     if(!link(e,m)){q=donor.qpost[m];tape[m]=donor.tape[m]}
     else{
       const u=e.Uexit[m]
       const productive=act[t]&&u===dest
       if(productive)q=-q
       if(u>=0)tape[m]=mod(u-q)
       if(productive&&z<N&&hit(L,z,tape[m])>=0){outcome.hit[z]=1;score++}
     }
   }
   const frame={send:act[t],heard:d,pin:j,mask,pole,aim:dest,last:last<0?-1:last,age:Math.min(t-last,25),effects:score,
      upper:m<N?q:0,letter:m<N?tape[m]:-1,history:archive}
   for(const k in frame)outcome[k][t]=frame[k]
   if(keepTrace&&[463,757,783,823,1023,1063,1291,1293,1295,1683,1723].includes(t)){
     traces.push({seed,extra,edit,repair:+!!force,t,pin:j,heard:d,last:frame.last,mask,pole,aim:dest,send:act[t],
       a:raw(f)[0],b:raw(f)[1],c:raw(f)[2],upperTick:m,upperLive:link(e,m),upperPole:q,outgoing:tape[m],
       arrivalLive:link(e,t-D),productiveArrival:+(outcome.hit[t]===1),credit:outcome.hit.subarray(0,t+1).filter(v=>v===1).length})
   }
 }
 // A forced sign cannot be represented by an NGI 25 action tape. Check
 // the launch logic in all unforced cases against the unmodified policy.
 if(!force){
   const referenceEpisode=episode(e,mode,{...knock(48),stop:'interval',mask:56,extra},donor)
   assert.deepEqual(referenceEpisode.heard,input);assert.deepEqual(referenceEpisode.acts,act)
   assert.equal(referenceEpisode.log.effects,score)
   assert.equal(referenceEpisode.log.witness,empty)
 }
 const result={extra,edit,force:+!!force,empty,offer,total:score,flips,writes,expenses,init,actions:act.reduce((a,b)=>a+b)}
 if(f){
   wait(f,N-elapsed);verify(N)
   const held=decode(raw(f))
   wait(f,4096);verify(N+4096)
   assert.deepEqual(decode(raw(f)),held)
   const undo=verify(-1,true)
   assert.deepEqual(decode(raw(f)),held)
   assert(Math.max(maxGap,maxDelta,undo)<1e-9)
   checks.push({seed,h:carrier.h,layout:carrier.layout,...result,heldMask:held.mask,heldPole:held.pole,maxGap,maxDelta,undo})
 }
 return {outcome,...result}
}
function compare(a,b,keys=Object.keys(a.outcome),t=0){
 for(const key of keys)assert.deepEqual(a.outcome[key].subarray(t),b.outcome[key].subarray(t),key)
}
function checkRun(e,extra,edit,force,carrier,doTrace=false){
 const scalar=branch(e,extra,edit,force)
 const physical=branch(e,extra,edit,force,carrier,doTrace)
 compare(scalar,physical)
 return physical
}
const common=makeCase(115100,20,1,0)
const carriers=[]
for(const layout of ['inspector','voting'])for(const h of [0,63,127,191]){
 const carrier=state(h,layout);carriers.push(carrier)
 for(let mask=0;mask<8;mask++)for(const sign of [1,-1]){
   const {old,g}=carrier.a,s=structuredClone(carrier.a.s),f=faces(s)
   put(f,mask,sign)
   wait(f,4096)
   const gap=audit(s,g,layout,old).gap
   const undo=rollback(s,g,layout,old).map
   assert.deepEqual(decode(raw(f)),{mask,pole:sign})
   assert.deepEqual(read(f),carrier.baseWord)
   durability.push({h,layout,mask,sign,gap,undo})
 }
 for(const extra of [0,1]){
    const run=(edit,force=null)=>checkRun(common,extra,edit,force,carrier,carriers.length===1)
    const x=run(0),y=run(1),r=run(1,{tick:1293,sign:x.outcome.pole[1293]})
    assert.deepEqual([x.total,y.total,r.total],extra?[100,27,100]:[30,103,30])
    compare(x,y,['send','last','mask','history'])
    compare(x,r,['send','last','mask','history','pole','aim','hit'])
    compare(x,r,['heard'],1294)
    assert.equal(x.outcome.pole[1293],-y.outcome.pole[1293])
    for(const key of ['heard','hit'])assert.equal(x.outcome[key].findIndex((v,i)=>i>1293&&v!==y.outcome[key][i]),1723)
    assert.equal(x.outcome.heard[1293],0);assert.equal(y.outcome.heard[1293],2)
 }
}
save('trace',traces);save('durability',durability)
const [names,...entries]=load('forks').trim().split('\n')
const cases=entries.map(l=>Object.fromEntries(l.split(',').map((s,i)=>[names.split(',')[i],isNaN(+s)?s:+s]))).filter(r=>r.opposite)
assert.equal(cases.length,8)
const other=[{seed:115100,D:20,b:1,mode:0,calendar:'free'},{seed:175132,D:19,b:0,mode:1,calendar:'free'},...cases]
for(const [index,row] of other.entries()){
 const {seed,D,b,mode,calendar}=row,e=makeCase(seed,D,b,mode,calendar),carrier=carriers[index%carriers.length]
 const test=(extra,force=null)=>checkRun(e,extra,0,force,carrier)
 const x=test(0),y=test(1)
 let j=x.offer
 while(j+2*D<N&&link(e,j+D))j+=2
 let k=j
 while(k+2*D<N&&!link(e,k+D))k+=2
 const from=j+2*D,swap=from+40,end=k+2*D
 let contacts=0
 for(let t=from;t<end;t+=2){
   assert.equal(x.outcome.heard[t],y.outcome.heard[t])
   assert.equal(x.outcome.pole[t],-y.outcome.pole[t])
   contacts+=+(x.outcome.heard[t]>=0)
 }
 const c=test(1,{tick:swap,sign:x.outcome.pole[swap]}),d=test(0,{tick:swap,sign:y.outcome.pole[swap]})
 const fields=['send','heard','mask','pole','aim','age','hit','history','upper','letter']
 compare(x,c,fields,swap);compare(y,d,fields,swap)
 swaps.push({seed,D,b,calendar,mode,offer:x.offer,from,end,swap,contacts,lastSkip:x.outcome.last[swap],lastRetry:y.outcome.last[swap],sameAge:+(x.outcome.last[swap]===y.outcome.last[swap]),skip:x.total,retry:y.total,swapIntoSkip:d.total,swapIntoRetry:c.total})
}
save('swaps',swaps);save('protected',checks)
console.log(durability.length,'held words',checks.length,'seven-triad runs',swaps.length,'exchanges',
  ...['maxGap','maxDelta','undo'].map(k=>Math.max(...checks.map(row=>row[k]))))
