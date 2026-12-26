import {writeFileSync,readFileSync} from 'node:fs'
import {gzipSync} from 'node:zlib'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import assert from 'node:assert/strict'
import {run} from './episode.mjs'
import {encode,decode,action} from './clock.mjs'
import {pack,unpack} from './packet.mjs'
const worlds=['long','brief','same']
const scenarios=[
 ...worlds.flatMap(world=>[false,true].map(learned=>({
   name:(learned?'learned-':'two-')+world,world,clean:true,learned,n:32}))),
 ...[
   {name:'alarm311',quantized:true},{name:'phase10',bits:10},{name:'phase8',bits:8},
   {name:'noise01',jitter:.1},{name:'noise1',jitter:1},{name:'noise16',jitter:16},
   {name:'shift5',slip:5},{name:'halfTurn',slip:180},{name:'oneFace5',slip:5,single:true},
   {name:'oneFace180',slip:180,single:true}
 ].map(test=>({...test,n:12,world:'brief'}))]
const jobs=scenarios.flatMap(mode=>Array.from({length:mode.n},(_,h)=>({mode,h})))
const parts=10
function save(name,content){
 const path=new URL(name,import.meta.url)
 const bytes=Buffer.from(content)
 if(process.env.NGI10_MATCH)assert(bytes.equals(readFileSync(path)),name+' differs')
 else writeFileSync(path,bytes)
}
const heading='mode,h,r,t,k,relative,advice,tie,x,n,refAsk,refRoute,refArrival,refNext,refCount,angle,readX,readN,sent,received,request,route,arrival,error,bit,heard,alarm,target,targetN,turnDeg,jitterDeg,xPost,nPost,otherX,otherN,otherDrift,holdDrift,cumulativeChecks,cumulativeErrors,visitTicks'
function summarize(subset){
 const m={},first={},transitions=[],probes=[]
 for(const key in subset[0].m){
   const v=subset.map(x=>x.m[key])
   m[key]=key.startsWith('max')?Math.max(...v):key.startsWith('min')?Math.min(...v):v.reduce((a,b)=>a+b,0)
 }
 for(const {h,fail} of subset)for(const [key,value] of Object.entries(fail)){
   first[key]??={h,...value}
 }
 for(let i=0;i<16;i++){
   const r=subset.map(x=>x.transitions[i])
   const sum=j=>r.reduce((a,b)=>a+b[j],0)
   if(sum(0))transitions.push({from:i>>2,to:i%4,writes:sum(0),mean:sum(1)/sum(0),peak:Math.max(...r.map(y=>y[2])),miss:sum(3)})
 }
 if(subset[0].probes[0].count)for(const [i,{deg}] of subset[0].probes.entries()){
   const r=subset.map(x=>x.probes[i])
   const sum=j=>r.reduce((a,b)=>a+b[j],0)
   probes.push({deg,count:sum('count'),wrong:sum('wrong'),decision:sum('decision'),maxError:Math.max(...r.map(y=>y.maxError))})
 }
 return {histories:subset.length,...m,transitions,probes,first}
}
if(isMainThread){
 for(let word=0;word<622;word++){
   const {x,ask}=unpack(word)
   assert.equal(pack(x,ask),word)
 }
 for(let n=0;n<4;n++)for(let i=-1000;i<=1000;i++){
   const x=i/1000,theta=encode(x,n),p=decode(theta)
   assert.equal(p.n,n);assert(Math.abs(p.x-x)<1e-12)
   const opposite=decode(theta+Math.PI)
   assert(Math.abs(opposite.x-x)<1e-12&&opposite.n===(n+2)%4)
   if(Math.abs(x)>.321)assert(action(p)!==action(opposite))
 }
 const result=(await Promise.all(Array.from({length:parts},async(_,id)=>{
   const worker=new Worker(new URL(import.meta.url),{workerData:id})
   return (await once(worker,'message'))[0]
 }))).flat().sort((a,b)=>a.job-b.job)
 const episodes=result.map(({data,...e})=>e),summary={}
 for(const m of scenarios){
   const s=summary[m.name]=summarize(episodes.filter(e=>e.mode===m.name))
   console.log(m.name,s.visits,s.asks,s.errors,s.askDiff,s.routeDiff,s.undoComplete,s.maxScore)
 }
 summary['brief12']=summarize(episodes.filter(e=>e.mode==='two-brief'&&e.h<12))
 for(const l of ['two','learned'])for(let h=0;h<32;h++){
   const [a,b,c]=worlds.map(w=>result.find(e=>e.h===h&&e.mode===l+'-'+w))
   assert.deepEqual(a.data.slice(0,2*(a.cut+4)).map(v=>v.slice(v.indexOf(','))),b.data.slice(0,2*(a.cut+4)).map(v=>v.slice(v.indexOf(','))))
   assert.deepEqual(a.data.slice(0,2*a.cut).map(v=>v.slice(v.indexOf(','))),c.data.slice(0,2*a.cut).map(v=>v.slice(v.indexOf(','))))
 }
 save('events.csv.gz',gzipSync([heading,...result.flatMap(e=>e.data),''].join('\n'),{level:6}))
 save('episodes.json',JSON.stringify(episodes)+'\n')
 save('summary.json',JSON.stringify({scenarios,summary},null,1)+'\n')
 console.log(process.env.NGI10_MATCH?'Three evidence files matched':'Three evidence files written')
}else{
 const rows=[]
 for(let i=workerData;i<jobs.length;i+=parts)rows.push({job:i,...run(jobs[i].mode,jobs[i].h)})
 parentPort.postMessage(rows)
}
