// Historical NGI09 together.mjs test harness adapted for six live faces.
// The grading table and the matched scalar control never enter clock.mjs.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {make,teach,observe,move,local,propose,payload,advanceAll,wrap,D,angle} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {rngFor,scale,rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {landscape,situation} from '../../NGI_09_20261225/world.mjs'
import {clock,action,decode,rho} from './clock.mjs'
import {learned} from '../decide.mjs'
const {PI,abs,sin,cos,asin,sign,max,min,acos,floor}=Math
const opts={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const ds=designs(true)
const archive=readFileSync(new URL('../../NGI_08_20261225/evidence/fresh/clean.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const valid=archive.shift().split(',').indexOf('valid')
const ids=archive.flatMap((r,i)=>+r.split(',')[valid]?[i]:[])
function prepare(d){
 const {labels,b,j}=d
 const s=make([b.row,b.bearing,d.inside,.271+d.group])
 for(const [i,{k,t}] of b.lessons.entries()){
   const z=scale(b.axes[k],t)
   teach(s,z,observe(s,z).response!==labels[k]*sign(t),i)
 }
 const old=b.axes.map(z=>observe(s,z).gain)
 const link=wire(s,'radio',opts),plan=propose(s,j,link.msg)
 assert(plan&&link.confirm())
 s.T=plan.T
 advanceAll(s,4096)
 return {s,old,setupRadio:link.record().ticks}
}
function numeric(p,e,mode){
 const {x,n}=p
 const ask=mode.learned?learned(x,n):abs(x)<=.32+1e-12||n>=2
 const route=ask?e.check:e.heard*(x>=-1e-12?1:-1)
 const y=+(e.times[+(route===1)]<6)
 const b=e.heard*route*(2*y-1)
 const surpr=b*x<-.2-2e-12
 return {ask,route,b,y,next:{x:(7*x+b)/8,n:surpr?(n+1)%4:0},bad:+(!e.tie&&!y)}
}
const probeDegrees=[.1,1,5,14,16]
export function run(mode,h){
 const index=ids[floor(h*ids.length/32)],d=ds[index],axes=d.b.axes
 const {s,old,setupRadio}=prepare(d)
 const env=landscape(81117151,h),turn=rngFor(750100+h),noise=rngFor(874401+h)
 const ctl=clock(s,h,mode)
 const target=d.labels.map((x,k)=>k===d.j?-x:x)
 const expected=axes.map(z=>observe(s,z).gain)
 const base=local(s.pair),opening=local(s.inner),width=payload(s.inner),edges=recover(base,abs(opening)/2,.5)
 const exact=[{x:0,n:0},{x:0,n:0}]
 const data=[],fail={},transitions=Array.from({length:16},()=>[0,0,0,0])
 const probes=probeDegrees.map(deg=>({deg,count:0,wrong:0,decision:0,maxError:0}))
 const m={visits:0,asks:0,errors:0,exactAsks:0,exactErrors:0,askDiff:0,routeDiff:0,packetDiff:0,
   alarmDiff:0,countDiff:0,scoreDiff:0,writeQuadrantDiff:0,fourths:0,post12Errors:0,post12Asks:0,
   zeroWithoutCheck:0,zeroLostSign:0,recovered:0,lagSum:0,
   forward:0,reverse:0,task:0,hold:0,setupRadio,undoRadio:0,undoHold:4096,
   setupDegrees:ctl.enrollment.reduce((a,b)=>a+b,0)/D,writeDegrees:0,plainDegrees:0,
   observations:0,wrongSign:0,guardLoss:0,gainLoss:0,wordLoss:0,edgeLoss:0,
   minMargin:90,maxTurn:0,maxOther:0,maxScore:0,maxHoldDrift:0,maxForecast:0,maxOuter:0,maxInner:0,maxGain:0,maxEdge:0,
   undoGranted:0,undoSigns:0,undoGain:0,undoOpinions:0,undoBase:0,undoComplete:0}
 const remember=(key,o)=>{if(!fail[key])fail[key]=o}
 function audit(r,when){
   const localM=local(s.pair),localW=local(s.inner)
   const A=abs(wrap(base-localM)),W=abs(wrap(opening-localW))
   const B=recover(localM,abs(localW)/2,.5)
   const err=B?max(...edges.map((x,k)=>abs(wrap(x-B[k])))):PI
   const G=max(...axes.map((z,k)=>abs(observe(s,z).gain-expected[k])))
   const normal=angle(s.T.map(([x,y])=>x*cos(localM)+y*sin(localM)))
   const margin=min(...axes.map(z=>asin(abs(cos(angle(z)-normal)))/D))
   const signs=deg=>axes.every((z,k)=>observe(s,rotate(z,deg*D)).response===target[k])
   const signOK=signs(0),marginOK=signs(-5)&&signs(5),wordOK=payload(s.inner)===width
   m.observations++;m.wrongSign+=+!signOK;m.guardLoss+=+!marginOK;m.gainLoss+=+(G>1e-9)
   m.wordLoss+=+!wordOK;m.edgeLoss+=+(err>1e-9)
   m.maxOuter=max(m.maxOuter,A);m.maxInner=max(m.maxInner,W);m.maxGain=max(m.maxGain,G)
   m.maxEdge=max(m.maxEdge,err);m.minMargin=min(m.minMargin,margin)
   if(!signOK||!marginOK||!wordOK||G>1e-9||err>1e-9||A>1e-9||W>1e-9)
     remember('guard',{r,when,A,W,G,margin,wordOK,signOK,marginOK,err,edgeReadable:!!B})
 }
 let recovery=0
 for(let r=0;r<256;r++){
   const t=env.events[r].t,dt=t-env.first
   const changed=mode.world==='long'||mode.world==='brief'&&dt<4
   const e=situation(h,env,changed?'surprise':'constant',r),k=+(e.s<0)
   if(r===64&&mode.slip){
     // One permanent mechanical displacement. Normal writes resume immediately.
     for(const face of (mode.single?[s.inner[1]]:s.inner))move(face,mode.slip*D)
   }
   const a0=ctl.angle(k),unused=ctl.angle(1-k),p0=decode(a0)
   if(mode.clean&&!mode.learned)for(const P of probes)for(const dir of [-1,1]){
     const p=decode(a0+dir*P.deg*D)
     P.count++;P.wrong+=+(p.n!==p0.n);P.decision+=+(action(p0)!==action(p))
     P.maxError=max(P.maxError,abs(p.x-p0.x))
     assert(abs(p.x-p0.x)<=2*abs(sin(P.deg*D))/rho+1e-12)
   }
   const p=exact[k],ref=numeric(p,e,mode)
   exact[k]=ref.next
   const office=ctl.offer(k)
   const choice=office.choose(e.heard,office.inspect?e.check:null)
   const y=+(e.times[+(choice.route===1)]<6),jitter=(mode.jitter??0)*(2*noise()-1)
   const v=choice.resolve(y,jitter)
   const bad=+(!e.tie&&!y),askDiff=v.ask!==ref.ask,routeDiff=v.route!==ref.route
   const alarmDiff=v.alarm!==(v.before.x*v.b<-.2-2e-12)
   if(!v.ask&&v.forecast===0){
     m.zeroWithoutCheck++;m.zeroLostSign+=+(v.before.x< -1e-12)
   }
   if(!k&&dt>=4&&dt<28&&!m.recovered){
     const expected=sign(env.reliability[0]-.5)*(mode.world==='long'?-1:1)
     recovery=(v.forecast>=0?1:-1)===expected?recovery+1:0
     if(recovery===4){m.recovered=1;m.lagSum=dt-7}
   }
   m.visits++;m.asks+=+v.ask;m.errors+=bad;m.exactAsks+=+ref.ask;m.exactErrors+=ref.bad
   m.askDiff+=+askDiff;m.routeDiff+=+routeDiff;m.packetDiff+=+(v.word!==v.received||v.bit!==v.b)
   m.alarmDiff+=+alarmDiff;m.fourths+=+(v.before.n===3&&v.alarm)
   if(!k&&dt>=4&&dt<16){m.post12Asks+=+v.ask;m.post12Errors+=bad}
   m.forward+=v.forward;m.reverse+=v.reverse;m.task+=v.task;m.hold+=4096
   m.maxForecast=max(m.maxForecast,abs(v.forecast-v.before.x))
   const degrees=abs(v.turn)/D
   m.writeDegrees+=degrees;m.maxTurn=max(m.maxTurn,degrees)
   m.plainDegrees+=abs(acos(v.before.x)-acos(v.next))/D
   const written=ctl.angle(k),writeMiss=decode(written).n!==v.count
   m.writeQuadrantDiff+=+writeMiss
   const tr=transitions[4*v.before.n+v.count]
   tr[0]++;tr[1]+=degrees;tr[2]=max(tr[2],degrees);tr[3]+=+writeMiss
   audit(r,'write')
   for(const group of [s.pair,[...s.inner,...ctl.extra]]){
     const spin=(2*turn()-1)*PI
     group.forEach(face=>move(face,spin))
   }
   ctl.wait(4096)
   for(const face of [...s.pair,...s.inner,...ctl.extra])assert.equal(face.m,0)
   audit(r,'hold')
   const delta=abs(wrap(ctl.angle(1-k)-unused)),residual=abs(wrap(ctl.angle(k)-written))
   m.maxOther=max(m.maxOther,delta);m.maxHoldDrift=max(m.maxHoldDrift,residual)
   const post=ctl.read(k),other=ctl.read(1-k),scoreErr=abs(post.x-ref.next.x)
   m.maxScore=max(m.maxScore,scoreErr,abs(other.x-exact[1-k].x))
   m.countDiff+=+(post.n!==ref.next.n)+ +(other.n!==exact[1-k].n)
   m.scoreDiff+=+(scoreErr>1e-9)+ +(abs(other.x-exact[1-k].x)>1e-9)
   const details={r,k,t,a:e.heard,p,read:v.before,ref,y,v,post,jitter}
   if(askDiff)remember('ask',details)
   if(routeDiff)remember('route',details)
   if(scoreErr>1e-9)remember('score',details)
   if(post.n!==ref.next.n)remember('count',details)
   if(alarmDiff)remember('alarm',details)
   if(writeMiss)remember('write',details)
   data.push([mode.name,h,r,t,k,dt,e.heard,+e.tie,p.x,p.n,+ref.ask,ref.route,ref.y,ref.next.x,ref.next.n,
     a0,v.before.x,v.before.n,v.word,v.received,+v.ask,v.route,y,bad,v.bit,v.b,+v.alarm,v.next,v.count,
     v.turn/D,jitter,post.x,post.n,other.x,other.n,delta,residual,m.asks,m.errors,m.forward+m.reverse+m.task+m.hold].join(','))
 }
 const before=[ctl.angle(0),ctl.angle(1)]
 const grant=wire(s,'radio',opts),undo=propose(s,d.j,grant.msg,true)
 if(undo&&grant.confirm()){m.undoGranted=1;s.T=undo.T}
 m.undoRadio=grant.record().ticks
 ctl.advanceExtra(m.undoRadio);ctl.wait(4096)
 m.undoSigns=+axes.every((z,k)=>observe(s,z).response===d.labels[k])
 m.undoGain=+axes.slice(0,2).every((z,k)=>abs(observe(s,z).gain-old[k])<1e-9)
 m.undoOpinions=+before.every((a,k)=>abs(wrap(ctl.angle(k)-a))<1e-9)
 m.undoBase=+(abs(wrap(local(s.pair)-base))<1e-9&&abs(wrap(local(s.inner)-opening))<1e-9)
 m.undoComplete=m.undoGranted*m.undoSigns*m.undoGain*m.undoOpinions*m.undoBase
 if(!m.undoComplete)remember('undo',{granted:m.undoGranted,signs:m.undoSigns,gain:m.undoGain,opinions:m.undoOpinions,base:m.undoBase})
 assert(m.maxForecast<=1/310+1e-12 && !m.packetDiff)
 if(mode.clean)assert((mode.learned||!Object.keys(fail).length)&&m.maxOther<1e-9&&m.maxHoldDrift<1e-9&&m.undoComplete)
 return {mode:mode.name,h,index,cut:env.first,m,probes,transitions,fail,data}
}
