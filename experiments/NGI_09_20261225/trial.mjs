// External paired grader. The participant has no copy of this grader or
// its world state in memory. No counterfactual feedback enters the IPC.
import {fork} from 'node:child_process'
import {once} from 'node:events'
import {createWriteStream,mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {createGzip} from 'node:zlib'
import {pipeline} from 'node:stream/promises'
import {methods,D,extra} from './learner.mjs'
import {seeds,histories,worlds,landscape,situation} from './world.mjs'
import assert from 'node:assert/strict'
const [bank,which,folder]=process.argv.slice(3)
const relay=which==='relay',mode=relay?'surprise':which
const policies=relay?['relay','rounded','disconnected','muteRelay']:methods
const tape=JSON.parse(readFileSync('guard/tape.json'))[['transport','cancel','mixed'].includes(mode)?'faulty':'clean']
const seed=seeds[bank],size=bank==='development'?8:relay?32:histories[bank]
assert(seed&&worlds.includes(mode))
mkdirSync(folder,{recursive:true})
const dest=folder+'/'+which
const enc=createGzip({level:2}),done=pipeline(enc,createWriteStream(dest+'.csv.gz'))
const child=fork(new URL('participant.mjs',import.meta.url),[],{serialization:'advanced',execArgv:[],windowsHide:true})
const ended=once(child,'exit').then(([code])=>({code}))
async function ask(op,payload){
 const response=once(child,'message')
 child.send({op,payload})
 const x=await Promise.race([response,ended])
 if(!Array.isArray(x))throw Error('participant exited with '+x.code)
 return x[0]
}
const fmt=x=>Math.round(x*1e10)/1e10
const header='h,round,source,policy,changeTime,backTime,quality,conflict,sent,received,echo,retry,delivered,wordSent,wordRead,planSafe,guardEcho,guardWrite,guardValid,guardLost,guardTicks,changeSuccess,staySuccess,better,predicted,alarm,checked,checkCue,chosen,success,error,updated,other,wrong,wrongAccept,wrongRefusal,wrongFollow,adviceIncorrect,cost,clockSteps,wireSteps,adviceSlots,planIndex'
enc.write(header+'\n')
const env=Array.from({length:size},(_,h)=>landscape(seed,h))
const pilot=policies.indexOf(relay?'relay':'phase'),num=pilot+1
let worst=0,compared=0,stats
const all=Object.fromEntries(policies.map(p=>[p,Array.from({length:size},()=>({}))]))
function add(g,e,check,choice,bad,success,err,active,ticks,x){
 g.n++;g.check+=check;g.bad+=bad;g.unchecked+=bad*(1-check)
 g.accept+=bad*+(choice===1);g.refuse+=bad*+(choice===-1)
 g.failure+=1-success;g.loss+=err*err;g.ticks+=ticks;g.retry+=e.retry
 g.mismatch+=+(e.heard!==e.sent);g.ties+=+e.tie
 g.wrongAdvice+=+(bad&&choice===e.heard);g.ignored+=+(bad&&choice!==e.heard)
 g.paidWrong+=+(check&&bad);g.changed+=+(choice===1)
 g.alarm+=active;g.predict+=x
}
const empty=()=>({n:0,check:0,bad:0,unchecked:0,accept:0,refuse:0,failure:0,loss:0,ticks:0,retry:0,mismatch:0,ties:0,wrongAdvice:0,ignored:0,paidWrong:0,changed:0,alarm:0,predict:0})
try{
 await ask('init',{seed,size,policies})
 for(let r=0;r<256;r++){
   const rows=env.map((w,h)=>situation(h,w,mode,r))
   const decisions=await ask('offer',rows.map(e=>[e.s,e.heard]))
   const actions=decisions.map(([,pay,guess],i)=>{
     const e=rows[Math.floor(i/policies.length)]
     const action=pay?e.check:guess
     return [action,+(e.times[+(action===1)]<6)]
   })
   const feedback=await ask('outcome',actions)
   if(feedback.stats)stats=feedback.stats
   let lines=''
   for(const [h,e] of rows.entries()){
     const idx=h*policies.length
     const paired=[[pilot,num],...(relay?[[2,3]]:[])]
     for(const [a,b] of paired){
       assert.deepEqual(decisions[idx+a].slice(1,4),decisions[idx+b].slice(1,4))
       worst=Math.max(worst,Math.abs(decisions[idx+a][0]-decisions[idx+b][0]));compared++
     }
     // Tie the background guard to an eight-request 08 history segment.
     // The shadow cannot change its pulses, advice, or writes.
     const log=tape[(r%8)*1024+(32*h+Math.floor(r/8))%1024]
     assert(log.writes===log.valid&&!log.lost&&(!log.writes||(!log.substituted&&log.guard&&log.ack===1)))
     for(const [k,p] of policies.entries()){
       const i=idx+k,[x,pay,guess,alarm,wire]=decisions[i],[action,success]=actions[i]
       const [pred,err,next,other]=feedback.obs[i]
       assert(Math.abs(pred-(1+x*action*e.heard)/2)<1e-12)
       const bad=+(!e.tie&&action!==e.road)
       const ticks=D+extra*pay+wire
       const cost=1-success+.2*pay
       lines+=[h,e.t,e.s,p,e.cut,e.back,e.quality.toFixed(2),e.conflict,e.sent,e.raw,e.echo,e.retry,e.heard,
        log.sent,log.heard,log.canPlan,log.asked,log.writes,log.valid,log.lost,log.ticks,e.changeUseful,e.stayUseful,e.best,fmt(pred),
        alarm,pay,pay?e.check:'',action,success,fmt(err),fmt(next),fmt(other),bad,+!!(bad&&action===1),
        +!!(bad&&action===-1),+!!(bad&&action===e.heard),+(!e.tie&&e.heard!==e.road),cost,ticks,wire,2+2*e.retry,log.i].join(',')+'\n'
       const v=all[p][h],put=key=>add(v[key]??=empty(),e,pay,action,bad,success,err,alarm,ticks,x)
       put('all')
       if(e.conflict)put('conflict')
       if(e.s<0)put('minus')
       else{
         const d=e.t-e.cut
         put('plus')
         if(d>=-16&&d<0)put('before')
         if(d>=0&&d<16)put('early')
         if(d>=16&&d<48)put('later')
         if(e.t>=e.back&&e.t<e.back+16)put('back')
         if(e.t>=e.back+16)put('backLate')
       }
     }
   }
   if(!enc.write(lines))await once(enc,'drain')
 }
 enc.end();await done
 assert.equal((await ended).code,0)
 for(const [p,a] of Object.entries(all))for(const v of a){
    assert.equal(v.all.n,256)
    if(['random','periodic','targeted'].includes(p))assert.equal(v.all.check,32)
 }
 for(const z of Object.values(stats))assert(z.hold<1e-8&&z.update<1e-8&&z.cross<1e-8)
 assert(worst<1e-8)
 writeFileSync(dest+'.json',JSON.stringify({seed,size,compared,worst,stats,all})+'\n')
 console.log(bank,which,size,compared,worst,stats[policies[pilot]])
}finally{if(child.connected)child.kill()}
