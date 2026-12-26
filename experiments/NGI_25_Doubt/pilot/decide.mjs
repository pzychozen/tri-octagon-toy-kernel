import {pair,mod,N,coin,run,fit,pred} from './forecast.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const folder=process.argv[2], sum=(rs,k)=>rs.reduce((v,x)=>v+x[k],0)
const csv=(name,rs)=>writeFileSync(name+'.csv',[Object.keys(rs[0]),...rs.map(Object.values)].map(a=>a.join(',')).join('\n')+'\n')
const blank=()=>new Int8Array(N).fill(-1)
const hit=(l,t,k)=>k>=0&&l.pin[t]>=0&&(l.reach[t]&(1<<k))?k:-1
const array=(n,f)=>Array.from({length:n},(_,i)=>f(i))
let training=0
function train(folder=process.argv[2]){
 if(training===34036)return training
 assert(folder,'Supply the replay directory')
 cache.clear();guess.clear()
 for(let s=15100;s<15228;s++){
 const T=pair(s,folder)
 for(const d of [15,16,17])for(const b of [0,1])for(const x of run(T,s,d,b,0).arrivals){fit(x);training++}
}
 assert.equal(training,34036)
 return training
}
// These are fixed before the paired test. Each entry remembers the two
// outcome forecasts. No feedback from alternate outcomes is available.
const cache=new Map()
function evidence(late,y,act,kind){
 const key=late.join()
 if(!cache.has(key)){
   const p=pred({late},'late',0),q=pred({late},'late',1)
   cache.set(key,[p,q])
 }
 const [p,q]=cache.get(key)
 const vote=(P,Q)=>Math.log2(1+(2*act-1)*.8*(Q-P)/(Q+P))
 if(kind==='count'&&y)return vote(1-p[0],1-q[0])
 if(kind==='pin'&&y){
   // Contact mass plus two moments of the labelled 120 degree triangle.
   const read=r=>{
     const M=1-r[0],X=2*r[1]-r[2]-r[3],Y=r[2]-r[3]
     return (2*M+[2*X,-X+3*Y,-X-3*Y][y-1])/6
   }
   assert(Math.abs(read(p)-p[y])<1e-12&&Math.abs(read(q)-q[y])<1e-12)
   return vote(read(p),read(q))
 }
 return vote(p[y],q[y])
}
// Outer calendar generated without knowing b, D or any inner observation.
// The phase-locked control has a compatible parity. Both have 25% skips.
function scene(T,seed,D,b,calendar){
 const [L,U]=T,open=new Uint8Array(N),flags=new Uint8Array(N),Uexit=blank()
 const rand=(t,a)=>coin(seed,D,b,t,a)
 const ext=(t,a)=>coin(seed+10000,0,0,t,a)
 if(calendar==='free'){
   for(let m=+(ext(0,77)<.5);m<N;){
     open[m]=+(ext(m,75)>=.25)
     const z=ext(m,76);m+=z<.08?1:z<.92?2:3
   }
 }else for(let m=(b+D)%2;m<N;m+=2)open[m]=+(rand(m,0)>=.25)
 let f=0
 for(let t=0;t<N;){
   const e=t+300+Math.floor(401*ext(t,83))
   flags.fill(f,t,Math.min(N,e));t=e;f^=1
 }
 for(let t=0;t<N;t++)if(open[t])Uexit[t]=U.pin[t]
 const offers=[],slots=[],isSlot=new Uint8Array(N)
 let next=0
 for(let t=b;t<N;t+=2)if(L.pin[t]>=0){
    offers.push(t)
    if(t>=next&&t+2*D<N){slots.push(t);isSlot[t]=1;next=t+2*D+2}
 }
 return {L,Uexit,upperReach:U.reach,flags,seed,D,b,calendar,rand,offers,slots,isSlot}
}
const cheap=(age=48)=>({kind:'cheap',age})
const full={kind:'all',age:Infinity}
const price=1,fee=2 // per 100 reward units
// Action codes 0 listen, 1 launch, 2 randomized withhold, 3 randomized launch.
const guess=new Map()
function forecast(early){
 const k=early.join()
 if(!guess.has(k))guess.set(k,1-pred({early},'early',1)[0])
 return guess.get(k)
}
function episode(env,mode,pol,donor=null,plan=null){
 const {L,Uexit,flags,replyOnly=false,seed,D,b,calendar,rand,slots,isSlot}=env
 const tape=blank(),dest=blank(),heard=blank(),qpost=blank(),acts=new Int8Array(N)
 const log={seed,D,b,calendar,mode,launch:0,probes:0,sentProbe:0,returns:0,effects:0,traffic:0,
  toLive:0,possible:0,resumed:0,productiveAgain:0,pauses:0,reopens:0,retakes:0,changed:0,alarm:0,knocks:0,witness:-1,net100:0}
 const kind=pol.kind,age=pol.age,cut=pol.cut??-1,half=pol.half??500
 const qdecay=Math.pow(.5,2/half),dueDecay=Math.pow(.5,2*D/half)
 for(let m=0;replyOnly!==true&&m<D;m++)if(Uexit[m]>=0)tape[m]=mod(Uexit[m]-1)
 let p=1,q=1,z=0,latest=-1e6,seq=0,wasStopped=false
 let lastKnock=-1e6,step=0,lastEvidence=-1e7,extra=pol.extra??0
 let totalEvidence=0,compatible=pol.mask??0
 let newLive=-1,opportunity=false,back=false,productive=false
 // A fixed delay lets the simulator queue a future reply now. The local
 // actor receives only its current due return, never a look at future rows.
 for(let t=b;t<N;t+=2){
    const j=L.pin[t],past=t-D
    const d=heard[t]=hit(L,t,past<0?-1:tape[past])
    if(d>=0){latest=t;log.traffic++;step=0}
    if(j>=0&&j===d)p=-p
    z*=qdecay
    const s=t-2*D
    if(d>=0&&pol.stop){
       let clue=false
       if(pol.mask){
          // Only the observer's clock and history of eligible lower openings.
          // Bits 0..5 represent candidate one-way delays 15..20.
          let now=0
          for(let i=0;i<6;i++){
             const prior=t-2*(15+i)
             if(prior>=0&&L.pin[prior]>=0)now|=1<<i
          }
          compatible&=now
          clue=pol.reset?!(now&pol.mask):!compatible
       }
       else{
          const old=pol.stop==='lag'?s+2:s
          clue=pol.stop==='any'||(pol.stop==='held'?!(acts[s]&1):old<0||L.pin[old]<0)
       }
       if(clue){
          if(lastEvidence<0)log.witness=t
          lastEvidence=t
       }
    }
    if(s>=0&&acts[s]>=2){
       const late=[dest[s],heard[t-2],acts[s-2]&1?dest[s-2]:-1,L.pin[t-2],L.reach[t-2],t%12]
       const was=z>=cut
       const incr=evidence(late,d+1,acts[s]&1,kind)
       totalEvidence+=incr
       if(totalEvidence>=Math.log2(20))log.alarm=1
       z=Math.max(-6,Math.min(6,z+incr))
       if(was!==(z>=cut))log.changed++
    }
    let a=0
    if(j>=0){
       dest[t]=mod(j-p)
       const recent=t-latest<=age,trust=z>=cut
       if(kind==='all'||kind==='cheap')a=+recent
       else if(kind==='knock'){
          const spacing=pol.back?Math.max(2*D+2,pol.gap)*2**Math.min(step,3):pol.gap
          a=+recent
          const keep=lastEvidence<0||t-lastEvidence>(pol.ttl??Infinity)
          if((keep||extra>0)&&!recent&&t-lastKnock>=spacing&&(!pol.once||!step)){
              if(!keep)extra--
              a=1;lastKnock=t;step++;log.knocks++
          }
       }
       else if(kind==='forecast')a=+(forecast([dest[t],j,d,t%12,L.reach[t],D%2])>=pol.limit)
       else if(kind==='plan')a=plan[t]
       else{
         if(!trust&&!wasStopped){log.pauses++;wasStopped=true}
         if(trust&&wasStopped&&kind!=='final'){log.reopens++;wasStopped=false}
         a=+(recent&&trust)
         const base=z*dueDecay
         const might=base+Math.log2(.2)<cut&&base+Math.log2(1.8)>=cut
         if(kind==='final'&&wasStopped)a=0
         const probe=kind==='final'&&wasStopped?false:kind==='random'?!!plan[t]:!!isSlot[t]&&recent&&(kind==='every'||might)
         if(probe){
            a=2+ +(rand(seq++,34)<.5)
            if(!trust)log.retakes++
         }
       }
       // Only used in the six single-action grading forks for seed 115100.
       if(pol.force===t){assert.equal(a,0);a=1;log.knocks++}
       acts[t]=a
       log.probes+=+(a>=2);log.sentProbe+=+(a===3);log.launch+=a&1
    }
    // Independent world and grading below. Only the due letter can come back.
    const m=t+D,e=t+2*D
    if(m>=N)continue
    const live=mode===2||mode!==3&&(flags[m]^mode)===1
    if(mode<2&&m>=2&&flags[m]!==flags[m-2]&&live){
       log.toLive++;newLive=m;opportunity=back=productive=false
    }
    const u=Uexit[m]
    const flip=live&&u>=0&&(a&1)&&u===dest[t]
    if(!live){
       q=donor.qpost[m];tape[m]=donor.tape[m]
    }else{
       if(flip)q=-q
       const atUpper=u>=0&&(a&1)&&!!(env.upperReach[m]&(1<<dest[t]))
       if(u>=0&&(!replyOnly||replyOnly===2&&m<900||atUpper))tape[m]=mod(u-q)
    }
    qpost[m]=q
    const ret=e<N&&hit(L,e,tape[m])>=0
    if(ret&&live&&(a&1)&&u>=0){
       if(flip)log.effects++
    }
    if(ret&&live&&u>=0&&(a&1)&&env.upperReach[m]&(1<<dest[t]))log.returns++
    if(live&&newLive>=0&&e<N&&j>=0){
       if(!opportunity){opportunity=true;log.possible++}
       if(!back&&(a&1)){log.resumed++;back=true}
       if(flip&&ret&&!productive){productive=true;log.productiveAgain++}
    }
 }
 log.net100=100*log.effects-price*log.launch-fee*(log.probes+log.knocks)
 return {log,acts,tape,qpost,heard}
}
function knock(gap,back=false){return {kind:'knock',age:24,gap,back}}
export {pair,mod,N,coin,run,fit,pred,train,scene,episode,cheap,full,knock,evidence,forecast,hit,array,blank,sum,price,fee}
if(import.meta.main){
train(folder)
// Check full launch replays against the unchanged upper simulator in NGI 24.
for(let s=15100;s<15104;s++){
 const T=pair(s,folder)
 for(const d of [15,16,17])for(const b of [0,1]){
    const env=scene(T,s,d,b,'paired')
    const test=episode(env,2,full),prior=run(T,s,d,b,.25,null,0)
    assert.deepEqual(test.heard,prior.heard)
    assert.equal(test.log.launch,prior.lo.filter(x=>x>=0).length)
    let n=0
    for(let t=0;t<N;t++)n+=+(prior.lo[t]>=0&&prior.turn[t+d]===1&&prior.heard[t+2*d]>=0)
    assert.equal(n,test.log.effects)
 }
}
const specs=[]
for(const age of [4,24,96]){
 specs.push(cheap(age))
 for(const half of [80,400,1600])for(const cut of [-.15,-.6,-1.4])
    specs.push({kind:'pin',age,half,cut})
}
for(const limit of [.01,.05,.15,.4])specs.push({kind:'forecast',limit})
function worlds(base,num,delays,fn){
 for(let s=base;s<base+num;s++){
   const T=pair(s,folder)
   for(const D of delays)for(const b of [0,1])for(const c of ['paired','free']){
      const e=scene(T,s,D,b,c),donor=episode(e,2,full)
      fn(e,donor)
   }
 }
}
const scores=specs.map(x=>({...x,score:0,probes:0,effects:0,launch:0}))
worlds(35100,64,[15,16,17],(e,donor)=>{
 for(const mode of [0,1])for(const x of scores){
    const a=episode(e,mode,x,donor).log
    x.score+=a.net100;x.probes+=a.probes;x.effects+=a.effects;x.launch+=a.launch
 }
})
function winner(k){return scores.filter(x=>x.kind===k).sort((a,b)=>b.score-a.score)[0]}
csv('fit',scores.map(x=>({kind:x.kind,age:x.age??'',half:x.half??'',cut:x.cut??'',limit:x.limit??'',score:x.score,probes:x.probes,effects:x.effects,launch:x.launch})))
const best=winner('pin'),silent=winner('cheap'),numeric=winner('forecast')
console.log('frozen',best,silent,numeric)
// Matched spending controls. Slot selection has a probe quota, never a
// target label. The second shuffle is a retrospective allocation control.
function reorder(list,e,key){
 const out=list.slice()
 for(let i=out.length-1;i>0;i--){
    const j=Math.floor(e.rand(i,key)*(i+1))
    const x=out[i];out[i]=out[j];out[j]=x
 }
 return out
}
function matched(e,result){
 const draws=new Uint8Array(N)
 for(const i of reorder(e.slots,e,37).slice(0,result.log.probes))draws[i]=1
 const plan=new Uint8Array(N)
 for(let a=0;a<e.offers.length;){
    let b=a+1
    while(b<e.offers.length&&Math.floor(e.offers[b]/240)===Math.floor(e.offers[a]/240))b++
    const x=e.offers.slice(a,b),y=reorder(x,e,99+a)
    for(let i=0;i<x.length;i++)plan[y[i]]=result.acts[x[i]]
    a=b
 }
 return {draws,plan}
}
const rows=[],alarms=[]
worlds(75100,128,[18,19,20],(env,donor)=>{
 for(const mode of [0,1]){
    const execute=(name,pol,plan=null)=>{
       const out=episode(env,mode,pol,donor,plan)
       rows.push({name,...out.log})
       return out
    }
    const all=execute('always',full)
    assert.deepEqual(all.heard,donor.heard)
    const obj=execute('adaptive',best)
    const {draws,plan}=matched(env,obj)
    const cash=execute('shuffleCost',{kind:'plan'},plan)
    const random=execute('randomProbe',{...best,kind:'random'},draws)
    for(const key of ['probes','sentProbe']){
       assert.equal(obj.log[key],random.log[key])
       assert.equal(obj.log[key],cash.log[key])
    }
    assert.equal(obj.log.launch,cash.log.launch)
    execute('silence',silent)
    execute('forecast',numeric)
    const scalar=execute('scalar',{...best,kind:'scalar'})
    assert.deepEqual(obj.acts,scalar.acts)
    execute('binary',{...best,kind:'count'})
    execute('allRecent',{...best,kind:'every'})
    execute('permanent',{...best,kind:'final'})
    execute('passive',{kind:'plan'},new Uint8Array(N))
 }
 const replay=episode(env,3,best,donor)
 assert.deepEqual(replay.heard,donor.heard)
 const live=episode(env,2,best)
 for(const [label,x] of [['live',live],['replay',replay]])alarms.push({label,...x.log})
})
const add=(x,rs)=>{
 const keys=Object.keys(rs[0]).slice(6)
 for(const k of keys)if(k!=='witness')x[k]=sum(rs,k)
 x.n=rs.length;x.score=x.net100/100
 return x
}
const table=[]
for(const calendar of ['paired','free','both'])for(const name of new Set(rows.map(r=>r.name))){
 const rs=rows.filter(r=>r.name===name&&(calendar==='both'||r.calendar===calendar))
 table.push(add({calendar,name},rs))
}
csv('episodes',rows);csv('totals',table);csv('alarm',alarms)
console.log('held-out',rows.length)
// Additional stress test. A responsive outer endpoint now emits only on
// a real upper contact. A replay plays the corresponding donor tape.
const candidates=[silent,...[6,12,24,48,96,192,384].map(g=>knock(g)),knock(24,true),knock(96,true)]
const costs=candidates.map(pol=>({kind:pol.kind,step:pol.gap??0,back:+!!pol.back,points:0}))
function stress(base,num,ds,apply){
 worlds(base,num,ds,(env,normal)=>{
   for(const replyOnly of [false,true]){
     const e={...env,replyOnly},donor=replyOnly?episode(e,2,full):normal
     for(const mode of [0,1])apply(e,mode,donor)
   }
 })
}
stress(35100,64,[15,16,17],(e,mode,donor)=>{
 candidates.forEach((pol,i)=>costs[i].points+=episode(e,mode,pol,donor).log.net100)
})
const picked=costs.reduce((a,b)=>a.points>=b.points?a:b)
const pulse=candidates[costs.indexOf(picked)]
console.log('restart calibrated',picked)
csv('restart-fit',costs)
const follow=[]
stress(95100,128,[18,19,20],(e,mode,donor)=>{
 const policies={always:full,silence:silent,single:{...knock(0),once:true},periodic:knock(24),backoff:knock(24,true),selected:pulse}
 for(const [name,pol] of Object.entries(policies)){
    const x=episode(e,mode,pol,donor)
    if(name==='always')assert.deepEqual(x.heard,donor.heard)
    if(e.replyOnly){
       const silentTest=episode(e,2,silent)
       assert.equal(silentTest.log.launch+silentTest.log.traffic,0)
    }
    follow.push({name,reply:+e.replyOnly,...x.log})
 }
})
const followTotals=[]
for(const reply of [0,1,2])for(const calendar of ['paired','free','both'])
for(const name of new Set(follow.map(r=>r.name))){
 const rs=follow.filter(r=>r.name===name&&(reply===2||r.reply===reply)&&(calendar==='both'||r.calendar===calendar))
 const z={reply,calendar,name,n:rs.length}
 for(const k of ['launch','knocks','returns','effects','traffic','possible','resumed','productiveAgain','net100'])z[k]=sum(rs,k)
 z.score=z.net100/100
 followTotals.push(z)
}
csv('restart',follow);csv('restart-totals',followTotals)
// Stop tests. The outer behavioral rule can be autonomous (0), reply only
// (1), or change from autonomous to reply only at remote tick 900 (2).
const options={keep:pulse,any:{...pulse,stop:'any'},held:{...pulse,stop:'held'},impossible:{...pulse,stop:'impossible'}}
const win=Object.keys(options).map(name=>({name,net100:0}))
stress(35100,64,[15,16,17],(e,mode,donor)=>{
 for(const r of win)r.net100+=episode(e,mode,options[r.name],donor).log.net100
})
const choice=win.reduce((a,b)=>a.net100>=b.net100?a:b)
csv('stop-fit',win);console.log('stopping selection',choice)
const finalRows=[]
worlds(115100,128,[18,19,20],(env,normal)=>{
 for(const reply of [0,1,2]){
    const e={...env,replyOnly:reply===1?true:reply}
    const donor=reply?episode(e,2,full):normal
    for(const mode of [0,1]){
       for(const [name,pol] of Object.entries({...options,
          interval:{...pulse,stop:'interval',mask:56},wide:{...pulse,stop:'wide',mask:63},
          isolated:{...pulse,stop:'isolated',mask:56,reset:true},age480:{...options.impossible,ttl:480},lag:{...pulse,stop:'lag'},silence:silent,always:full})){
          const r=episode(e,mode,pol,donor)
          if(name==='always')assert.deepEqual(donor.heard,r.heard)
          if(reply===1&&(pol.stop==='impossible'||pol.mask))assert.equal(r.log.witness,-1)
          finalRows.push({name,reply,...r.log})
       }
    }
 }
})
const stopTotals=[]
for(const reply of [0,1,2,3])for(const calendar of ['paired','free','both'])
for(const name of new Set(finalRows.map(r=>r.name))){
 const rs=finalRows.filter(r=>r.name===name&&(reply===3?r.reply<2:r.reply===reply)&&(calendar==='both'||r.calendar===calendar))
 const z={reply,calendar,name,n:rs.length,detected:rs.filter(x=>x.witness>=0).length}
 for(const k of ['launch','knocks','returns','effects','traffic','possible','resumed','productiveAgain','net100'])z[k]=sum(rs,k)
 z.score=z.net100/100
 stopTotals.push(z)
}
csv('stops',finalRows);csv('stop-totals',stopTotals)
// Reproduce the two A contacts and compare the decisions they trigger.
{
 const e=scene(pair(115100,folder),115100,20,1,'free')
 const donor=episode(e,2,full)
 for(const reset of [true,false]){
    const x=episode(e,0,{...pulse,stop:'interval',mask:56,reset},donor)
    const candidates=t=>[18,19,20].filter(d=>t>=2*d&&e.L.pin[t-2*d]>=0)
    assert.equal(x.heard[463],0)
    assert.equal(x.heard[757],0)
    assert.deepEqual(candidates(463),[18,20])
    assert.deepEqual(candidates(757),[19])
    assert.equal(x.log.witness,reset?-1:757)
    assert.equal(x.log.effects,reset?100:30)
    console.log('A twice', {reset,at463:candidates(463),at757:candidates(757),
       decision:x.log.witness,productive:x.log.effects})
 }
}
// Isolate the action in this case. These forced launches cannot train the actor.
{
 const e=scene(pair(115100,folder),115100,20,1,'free')
 const donor=episode(e,2,full),policy={...pulse,stop:'interval',mask:56}
 const read=cfg=>episode(e,0,{...policy,...cfg},donor)
 const once=read({extra:1}),stop=read({}),local=read({reset:true})
 const diffs=array(N,t=>t).filter(t=>local.acts[t]!==stop.acts[t])
 assert.deepEqual(diffs,[783,945,1041,1335,1457,1647])
 const first=k=>once[k].findIndex((v,i)=>v!==stop[k][i])
 assert.deepEqual([first('acts'),first('qpost'),first('heard')],[783,803,823])
 assert.deepEqual([once.qpost[803],stop.qpost[803],once.heard[823],stop.heard[823]],[1,-1,0,2])
 assert.deepEqual([once.log.effects,once.log.launch,stop.log.effects,stop.log.launch],[100,803,30,801])
 const rescues=diffs.map(force=>read({force}).log.effects)
 assert.deepEqual(rescues,[100,30,30,30,30,30])
 assert.deepEqual(once.acts,read({force:783}).acts)
 console.log('one extra attempt',diffs,rescues)
}
// Fresh pairs. A policy with one spare retry spends it at the first otherwise
// suppressed eligible retry. Hearing a contact never replenishes this allowance.
const finalCheck=[],checks={
 keep:pulse,silence:silent,always:full,exact:options.impossible,
 exactOnce:{...options.impossible,extra:1},interval:{...pulse,stop:'interval',mask:56},
 intervalOnce:{...pulse,stop:'interval',mask:56,extra:1}
}
stress(135100,128,[18,19,20],(env,mode,donor)=>{
 const here={}
 for(const [name,pol] of Object.entries(checks)){
   const result=episode(env,mode,pol,donor)
   if(name==='always')assert.deepEqual(result.heard,donor.heard)
   if(env.replyOnly&&pol.stop)assert.deepEqual(result.acts,here.keep.acts,
      'reply-only branch must retain retries')
   here[name]=result
   finalCheck.push({name,reply:+env.replyOnly,...result.log})
 }
})
csv('retry',finalCheck)
for(const name of Object.keys(checks)){
 const rs=finalCheck.filter(r=>r.name===name)
 console.log(name,rs.length,...['launch','knocks','effects','net100'].map(k=>sum(rs,k)))
}

}
