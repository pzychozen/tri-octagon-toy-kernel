// NGI 25. False exclusions and the price of reopening.
// One launch each way per scheduled tick at most. A delayed answer is held
// in transit after its upper pin has been chosen. All grades use source times.
import {pair,tape as readTape} from '../NGI_24_Influence/pilot/listen.mjs'
import {scene,episode,knock,full,mod,coin,N} from './pilot/decide.mjs'
import {frozen} from './judgment/frozen.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const folder=process.argv[2],records=[],totals={},witness=[]
const fill=()=>new Int32Array(N).fill(-1)
const policies=['recent','retry','fixed','single','expiry','doubt','strength','guard','pinDoubt','pinStrength','trained','noCount','assume19']
function setup(L,U,other,seed,D,b,world,pattern){
 const e=scene([L,U],seed,D,b,'free')
 const varying=world==='drift',lag=world==='hold',foreign=world==='foreign'||world==='parity'
 const d=Array.from({length:N},(_,t)=>varying?18+[0,1,2,1][(Math.floor(t/150)+seed)%4]:D)
 const independent=t=>pattern==='open'||(pattern==='close'&&t<900)||(pattern==='wake'&&t>=900)
 return {...e,L,U,donorL:foreign?other:L,world,d,wait:lag?2:0,pattern,independent,foreign}
}
function apply(e,mode,policy,donor){
 const {L,U,flags,Uexit,b,d,wait,independent,foreign,world,seed,pattern,D}=e
 const always=!donor,lo=always?e.donorL:L,phase=(always&&world==='parity')?1-b:b
 const actor=['trained','noCount','assume19'].includes(policy)?frozen(world==='drift'||policy==='assume19'?19:D,policy==='noCount'?'strength':'doubt'):null
 const upAt=fill(),downAt=fill(),out=fill(),high=fill(),effect=new Uint8Array(N)
 const z={world,pattern,policy,seed,D:varyDelay(world,D),b,mode,heard:0,launch:0,retries:0,effects:0,points100:0,excluded:0,invalid:0,after:0,afterEffects:0,passive:0,reconsider:0,collisions:0,softClues:0}
 let p=1,q=1,history=7,last=-1e6,knocked=-1e6,lastLaunch=-1e6,lastClue=-1e6
 let x=1,c=0,until=-1,trigger=-1
 // The controller never sees the donor, delay path, upper pin, flag or grade.
 const revise=v=>{
   c=v*x<-.20-2e-12&&c<4?c+1:0
   x=(7*x+v)/8
   z.passive++
   until=-1
 }
 for(let t=0;t<N;t++){
   const m=downAt[t],j=lo.pin[t],eligible=(t&1)===phase&&j>=0
   const r=m>=0?out[m]:-1,heard=eligible&&r>=0&&!!(lo.reach[t]&(1<<r))
   if(heard){
     if(r===j)p*=-1
     last=t;z.heard++
     if(effect[m]){z.effects++;if(t>=900)z.afterEffects++}
   }
   if(!always&&heard){
     let now=0
     for(let a=0;a<3;a++){
       const s=t-36-2*a
       if(s>=0&&lo.pin[s]>=0&&(s&1)===phase)now|=1<<a
     }
     history&=now
     // guard uses only declared support of possible lags and calendars.
     // Every eligible lower launch has the same parity as t.
     const safe=!foreign&&!(now||t>=42&&lo.pin[t-42]>=0)
     const impossible=policy==='fixed'||policy.startsWith('pin')?history===0:policy==='single'?now===0:safe
     if(impossible&&!actor&&policy!=='retry'&&policy!=='recent'){
        if(trigger<0){
          trigger=t;z.excluded=1
          if(pattern==='reply'||(pattern==='wake'&&t<900)){
            z.invalid++
            if(!witness.some(w=>w.world===world&&w.policy===policy))witness.push({world,policy,pattern,seed,D,b,mode,t,now,history})
          }
        }
        lastClue=t
     }
   }
   // Ask whether a stretch of passive listening after all live launches have
   // cleared produces any traffic. One outcome per window. Never grade it as
   // evidence of a live response, since a recording may initiate too.
   if(trigger>=0&&(policy==='doubt'||policy==='strength'||policy.startsWith('pin'))){
      if(until>=0){
        if(heard)revise(1)
        else if(t===until)revise(-1)
      }
      if(until<0&&t-lastLaunch>42&&!heard)until=t+48
   }
   const choice=actor&&(t&1)===phase?actor(t,eligible,heard):null
   if(choice)z.softClues+=choice.clue
   if(eligible){
     const normal=t-last<=24
     let tryAgain=trigger<0||policy==='retry'
     if(policy==='expiry'&&t-lastClue>480)tryAgain=true
     if((policy==='doubt'||policy==='strength'||policy.startsWith('pin'))&&(x<=.32+1e-12||(policy==='doubt'||policy==='pinDoubt')&&c>=2))tryAgain=true
     const retry=choice?choice.retry:!always&&!normal&&policy!=='recent'&&tryAgain&&t-knocked>=48
     if(choice?choice.send:always||normal||retry){
        if(retry){z.retries++;knocked=t;if(trigger>=0)z.reconsider++}
        z.launch++;lastLaunch=t;until=-1
        if(t+d[t]<N){assert.equal(upAt[t+d[t]],-1);upAt[t+d[t]]=mod(j-p)}
     }
   }
   const u=Uexit[t],a=upAt[t]
   if(!always&&!(flags[t]^mode)){
     q=donor.high[t];out[t]=donor.out[t]
   }else if(u>=0){
     const reached=a>=0&&!!(U.reach[t]&(1<<a))
     if(a===u){q=-q;effect[t]=1}
     if(reached||independent(t))out[t]=mod(u-q)
   }
   high[t]=q
   const dest=t+wait+d[t]
   if(out[t]>=0&&dest<N){
     if(downAt[dest]<0)downAt[dest]=t
     else z.collisions++ // earliest departure owns a simultaneous arrival
   }
 }
 z.after=+(trigger>=900)
 z.points100=100*z.effects-z.launch-2*z.retries
 if(policy==='guard'||policy==='doubt'||policy==='expiry'||policy==='strength')assert.equal(z.invalid,0)
 if(policy==='single'&&['drift','shared'].includes(world))assert.equal(z.invalid,0)
 return {z,out,high}
}
function varyDelay(world,D){return world==='drift'?'varies':D}
function report(row){
 records.push(row)
 const {world,policy,pattern}=row
 const z=totals[[world,pattern,policy]]??={world,pattern,policy,n:0}
 z.n++
 for(const key of Object.keys(row).slice(7))z[key]=(z[key]||0)+row[key]
}
let checks=0
for(let seed=175100;seed<175228;seed++){
 const [L,U]=pair(seed,folder),other=readTape(seed+20000,0,folder)
 for(const b of [0,1])for(const D of [18,19,20]){
   for(const world of ['shared','drift','hold','foreign','parity'])for(const pattern of ['reply','open','wake','close']){
    if(world!=='shared'&&pattern!=='reply'&&pattern!=='open')continue
    if(world==='drift'&&D!==18)continue
    const e=setup(L,U,other,seed,D,b,world,pattern)
    const donor=apply(e,2,'full')
    for(const mode of [0,1])for(const policy of policies){
      const r=apply(e,mode,policy,donor).z
      if(world==='shared'&&['open','reply'].includes(pattern)&&['retry','fixed'].includes(policy)){
         const config={...e,replyOnly:pattern==='reply'}
         const reference=episode(config,mode,policy==='fixed'?{...knock(48),stop:'interval',mask:56}:knock(48),episode(config,2,full))
         const h=reference.log
         assert.deepEqual([r.heard,r.launch,r.retries,r.effects,r.points100],[h.traffic,h.launch,h.knocks,h.effects,h.net100])
         checks++
      }
      report(r)
    }
   }
 }
}
for(const [name,rows] of [['conditions',Object.values(totals)],['sessions',records],['failures',witness]]){
 const body=[Object.keys(rows[0]),...rows.map(Object.values)].map(a=>a.join(',')).join('\n')+'\n'
 const file=new URL(name+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(file,body)
 else assert.ok(readFileSync(file,'utf8').replaceAll('\r','')===body,name+' changed')
}
console.log('Events verified',records.length,'paired checks against the pilot',checks)
