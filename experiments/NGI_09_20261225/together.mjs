// Post-freeze coexistence control. Put BOTH forecasts at the inner clock.
// Two added rotating faces share the original inner second face as reference.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import assert from 'node:assert/strict'
import {designs} from '../NGI_06_20261225/study.mjs'
import {make,teach,observe,move,local,propose,payload,advanceAll,wrap,D} from '../NGI_08_20261225/reader.mjs'
import {wire} from '../NGI_08_20261225/channel.mjs'
import {send,ack} from '../NGI_08_20261225/link/radio.mjs'
import {recover} from '../NGI_07_20261225/clock.mjs'
import {make as newPair,advance,startRows,rngFor,scale,rotate} from '../NGI_05_20261225/continuous/receiver.mjs'
import {seeds,landscape,situation} from './world.mjs'
const {PI,abs,sign,acos,cos,round,min,max}=Math
const opts={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const n=32,parts=4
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
 return {s,old}
}
function controller(s,added){
 const angle=k=>local([added[k],s.inner[1]])
 const read=k=>cos(angle(k))
 const latch=[false,false]
 added.forEach((x,k)=>move(x,PI/2-angle(k)))
 const advanceExtra=ticks=>advance({pair:added},ticks)
 const wait=ticks=>{advanceAll(s,ticks);advanceExtra(ticks)}
 function offer(k,advice){
   const word=round((1+read(k))*255)
   const packet=send(s.inner,s.pair,word,{})
   advanceExtra(packet.ticks)
   if(packet.word===null||packet.word>510)throw Error('incomplete forecast')
   const x=packet.word/255-1
   const inspect=abs(x)<=.32+1e-12||latch[k]
   const choose=cue=>{
     const selected=inspect?cue:x>=-1e-12?advice:-advice
     const expected=(1+x*selected*advice)/2
     wait(10+2*inspect)
     function resolve(onTime){
       const error=onTime-expected
       latch[k]=abs(error)>.6+1e-12
       const affirm=selected*advice*(2*onTime-1)>0
       const reply=ack(s.pair,s.inner,affirm)
       advanceExtra(reply.ticks)
       if(reply.word===null)throw Error('feedback missing')
       const z=angle(k)
       move(added[k],wrap(acos(min(1,max(-1,(7*cos(z)+2*reply.word-1)/8)))-z))
       return {word,received:packet.word,affirm,report:reply.word,error}
     }
     return {selected,expected,resolve}
   }
   return {inspect,choose}
 }
 return {offer,read,wait,advanceExtra}
}
function run(h,d,index,reference){
 const env=landscape(seeds.fresh,h)
 const {s,old}=prepare(d)
 const extra=startRows(4292510+h,2).map(r=>newPair('fixed',r,0).pair[0])
 const base=local(s.pair),opening=local(s.inner),word=payload(s.inner)
 const edges=recover(base,abs(opening)/2,.5)
 const ctl=controller(s,extra),rng=rngFor(7295123+h)
 const L=d.labels.map((x,k)=>k===d.j?-x:x),axes=d.b.axes
 const expected=axes.map(z=>observe(s,z).gain),scores=[0,0]
 const result={h,index,checks:0,bad:0,disagree:0,packetFaults:0,guardLoss:0,signLoss:0,edgeLoss:0,
   gainLoss:0,wordLoss:0,scoreLoss:0,maxScoreError:0,maxGainError:0,maxEdgeError:0,holds:0,undo:0}
 function audit(){
   const measured=axes.map(z=>observe(s,z).gain)
   const signs=deg=>axes.every((z,i)=>observe(s,rotate(z,deg*D)).response===L[i])
   const B=recover(local(s.pair),abs(local(s.inner))/2,.5)
   const error=B?max(...edges.map((x,i)=>abs(wrap(x-B[i])))):Infinity
   const g=max(...measured.map((x,i)=>abs(x-expected[i])))
   const u=max(...scores.map((x,i)=>abs(x-ctl.read(i))))
   result.maxGainError=max(result.maxGainError,g)
   result.maxScoreError=max(result.maxScoreError,u)
   result.maxEdgeError=max(result.maxEdgeError,error)
   result.edgeLoss+=+(error>=1e-9);result.wordLoss+=+(payload(s.inner)!==word)
   result.guardLoss+=+![-5,5].every(signs);result.signLoss+=+!signs(0)
   result.gainLoss+=+(g>=1e-9);result.scoreLoss+=+(u>=1e-9)
 }
 for(let r=0;r<256;r++){
    const e=situation(h,env,'surprise',r),k=+(e.s<0)
    const {inspect,choose}=ctl.offer(k,e.heard)
    const {selected,resolve}=choose(inspect?e.check:null)
    const outcome=+(e.times[+(selected===1)]<6)
    const v=resolve(outcome)
    result.packetFaults+=+(v.word!==v.received||+v.affirm!==v.report)
    scores[k]=(7*scores[k]+selected*e.heard*(2*outcome-1))/8
    result.checks+=+inspect;result.bad+=+(!e.tie&&!outcome)
    const ref=reference.get([h,e.t,e.s].join('/'))
    result.disagree+=+(ref!==[+inspect,selected,outcome].join('/'))
    audit()
    for(const group of [s.pair,[...s.inner,...extra]]){
      const turn=(2*rng()-1)*PI
      group.forEach(x=>move(x,turn))
    }
    ctl.wait(4096);result.holds++;audit()
 }
 const grant=wire(s,'radio',opts),undo=propose(s,d.j,grant.msg,true)
 assert(undo&&grant.confirm())
 ctl.advanceExtra(grant.record().ticks)
 s.T=undo.T;ctl.wait(4096)
 result.undo=+(axes.every((z,j)=>observe(s,z).response===d.labels[j])&&
  axes.slice(0,2).every((z,j)=>abs(observe(s,z).gain-old[j])<1e-9)&&scores.every((v,k)=>abs(v-ctl.read(k))<1e-9))
 return result
}
if(isMainThread){
 const results=(await Promise.all(Array.from({length:parts},async(_,id)=>{
  const worker=new Worker(new URL(import.meta.url),{workerData:id})
  return (await once(worker,'message'))[0]
 }))).flat().sort((a,b)=>a.h-b.h)
 const summary={}
 for(const k of Object.keys(results[0]).slice(2)){
    const v=results.map(r=>r[k])
    summary[k]=k.startsWith('max')?max(...v):v.reduce((x,y)=>x+y,0)
 }
 const text=JSON.stringify({summary,results},null,1)+'\n'
 if(process.env.NINE_MATCH)assert.equal(readFileSync('together.json','utf8'),text)
 else writeFileSync('together.json',text)
 console.log(summary)
}else{
 const ds=designs(true)
 const log=readFileSync('../NGI_08_20261225/evidence/fresh/clean.csv','utf8').trim().split(/\r?\n/)
 const field=log.shift().split(',').indexOf('valid')
 const idx=log.flatMap((r,i)=>+r.split(',')[field]?[i]:[])
 const table=gunzipSync(readFileSync('evidence/relay.csv.gz')).toString('utf8').trimEnd().split('\n')
 const reference=new Map()
 for(const row of table){
   const z=row.split(',')
   if(z[3]==='relay')reference.set(z.slice(0,3).join('/'),[z[26],z[28],z[29]].join('/'))
 }
 const rows=[]
 for(let h=workerData;h<n;h+=parts){
   const index=idx[Math.floor(h*idx.length/n)]
   rows.push(run(h,ds[index],index,reference))
 }
 parentPort.postMessage(rows)
}
