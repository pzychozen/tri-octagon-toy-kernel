import {draw,banks,forks,street,rng} from './streets.mjs'
import {create,offer,act,update,value,empty,record} from './decide.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
export const train=JSON.parse(readFileSync((process.env.TEN_OUT||'.')+'/training.json'))
export function settings(acc,budget,price,policy,natural=false){
 const table=policy==='pooled'?[train.high.pooled]:policy==='local'?train.low.cells:train.high.cells
 return {acc,budget,price,policy,table,natural}
}
export const stats=['visits','asked','paid','refused','misses','errors','Berrors','wrongPlus','wrongMinus','help','harm','neutral','during4','next12','checks12','outage8','parks','firstVoteOld','denied','oppose','restored','committed','falseCommit','unresolved','pending','reads','flags','detected','falseFlag','blockChecks','blockFlags','recovered','delay','firstCheck','lag','firstDiff','penalty']
function blank(){
 return {visits:0,asked:0,paid:0,refused:0,misses:0,errors:0,Berrors:0,wrongPlus:0,wrongMinus:0,help:0,harm:0,neutral:0,during4:0,next12:0,checks12:0,outage8:0,parks:0,firstVoteOld:0,denied:0,oppose:0,restored:0,committed:0,falseCommit:0,unresolved:0,pending:0,reads:0,flags:0,detected:0,falseFlag:0,blockChecks:0,blockFlags:0,recovered:0,delay:0,firstCheck:0,lag:0,firstDiff:0,penalty:0}
}
// Exact equality of hidden-fork prefixes and B using integer encodings,
// no hash and no tolerance. Encodes pre-choice switch, observation, and action.
function mark(o,r,route,y,b,after){
 const mask=+o.want+2*o.pay+4*o.freeze+8*(o.dir>0)+16*(r.a>0)
 return mask +32*(o.pay&&r.cue>0)+64*(route>0)+128*y+256*(b>0)+512*after.n+2048*after.step+16384*after.votes
}
export function run(w,fork,streets,opt,reference,trace=null){
 const {budget,policy,price,table}=opt
 const s=[0,1].map(()=>create(policy,budget,price,table))
 const m=blank(),end=fork==='outage'?12:4
 let ok=0
 for(let i=0;i<w.events.length;i++){
   const e=w.events[i],{k,d}=e,r=streets[i],q=s[k]
   const x=q.x,n=q.n,step=q.step
   const o=offer(q,q.context&&r.flag)
   const route=act(o,r.a,o.pay?r.cue:null)
   const y=+(r.both||r.good===route)
   const b=r.a*route*(2*y-1)
   const op=update(q,o,b)
   const code=mark(o,r,route,y,b,q)
   if(fork==='lasting'){reference.codes[i]=code;reference.x[i]=q.x}
   else{
     if(k||d<(fork==='steady'?0:4)){
       if(code!==reference.codes[i]||q.x!==reference.x[i])throw Error('information leak')
     }else if(!m.firstDiff&&(code!==reference.codes[i]||q.x!==reference.x[i]))m.firstDiff=d+1
   }
   // Ground truth is consulted here solely for grading.
   const err=+(r.good!==0&&!y),alt=r.a*o.dir
   m.visits++;m.asked+=o.want;m.paid+=o.pay;m.refused+=o.want&&!o.pay
   m.misses+=1-y;m.errors+=err;m.Berrors+=k*err
   if(err){if(route===1)m.wrongPlus++;else m.wrongMinus++}
   if(o.pay){
     if(r.good&&alt!==r.good&&y)m.help++
     else if(alt===r.good&&!y)m.harm++
     else m.neutral++
   }
   if(q.context){
     m.reads++;m.flags+=o.freeze
     if(o.freeze){if(!r.good&&!r.both)m.detected++;else m.falseFlag++}
   }
   m.parks+=op==='park';m.firstVoteOld+=op==='cancel';m.denied+=op==='denied'
   m.oppose+=step>1&&!o.freeze;m.restored+=op==='restore'
   if(op==='commit'){m.committed++;m.falseCommit+=Math.sign(q.x)!==r.target}
   if(!k){
     if(d>=0&&d<4)m.during4+=err
     if(d>=4&&d<16){m.next12+=err;m.checks12+=o.pay}
     if(d>=4&&d<12&&fork==='outage'){m.outage8+=1-y;m.blockChecks+=o.pay;m.blockFlags+=o.freeze}
     if(!m.firstCheck&&d>=0&&d<24&&o.pay){m.firstCheck=1;m.lag=d}
     if(d>=end&&d<end+24&&!m.recovered){
       ok=o.dir===r.target?ok+1:0
       if(ok===4){m.recovered=1;m.delay=d-end-3}
     }
   }
   if(trace)trace.push({t:e.t+1,k,d,a:r.a,x,n,step,dir:o.dir,want:+o.want,pay:+o.pay,flag:+o.freeze,cue:o.pay?r.cue:0,route,y,b,op,next:q.x,nextStep:q.step,votes:q.votes,err,target:r.target})
 }
 m.pending=s.filter(q=>q.step).length
 m.unresolved=1-m.recovered
 m.penalty=m.errors+price*m.paid+.01*m.reads
 if(m.help+m.harm+m.neutral!==m.paid||m.wrongPlus+m.wrongMinus!==m.errors||
    m.parks!==m.denied+m.firstVoteOld+m.restored+m.committed+m.pending)throw Error('count mismatch')
 return m
}
export function configs(){
 const core=['habit','frozen','uncertain','one','two','flip','trial','learned','combined','pooled','sensor','sensorTrial']
 const rows=[]
 for(const acc of [.95,.70])for(const budget of ['free','fixed','refill']){
   for(const p of acc===.95?core:[...core,'local'])rows.push(settings(acc,budget,.1,p))
 }
 for(const price of [.035,.20])for(const p of ['one','two','trial','learned','combined'])rows.push(settings(.95,'free',price,p))
 for(const p of core)rows.push(settings(.95,'free',.10,p,true))
 return rows
}
export function referenceFor(w){return {codes:new Int32Array(w.events.length),x:new Float64Array(w.events.length)}}
export const worlds=(w,acc,natural=false)=>forks.map(fork=>w.events.map(e=>street(e,fork,acc,natural)))
export const id=o=>[o.natural?'stochastic':'challenge',o.acc,o.budget,o.price,o.policy].join('_')
export const configured=configs()
