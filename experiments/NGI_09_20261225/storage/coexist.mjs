// Isolated NGI 09 coordinate test. Parent and grader hold the old lessons.
// The scoring operations receive only live faces, selected source and new bit.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import assert from 'node:assert/strict'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {make,local,teach,advanceAll,observe,estimate,bearing,move,propose,payload,D,wrap} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {make as extraPair,rngFor,rotate,scale,startRows,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {abs,cos,acos,max,min,PI,sign}=Math, tol=1e-9
const options={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const distance=(a,b)=>max(...a.map((x,i)=>abs(x-b[i])))
const Q=x=>sign(x)*Math.floor(abs(x)*5+.5+1e-12)/5
const initial=s=>[local(s.pair),local(s.inner)]
const gains=(s,axes)=>axes.map(z=>observe(s,z).gain)
const signs=(s,axes,L,turn=0)=>axes.map((z,i)=>observe(s,rotate(z,turn*D)).response===L[i])
const yes=x=>x.every(Boolean)
function states(fresh){
 const all=designs(fresh),bank=fresh?'fresh':'original'
 const csv=readFileSync(new URL('../../NGI_08_20261225/evidence/'+bank+'/clean.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
 const col=csv.shift().split(',').indexOf('valid')
 const rows=startRows(190849+fresh,2048),out=[]
 for(const [i,d] of all.entries()){
   const {b,j,labels}=d
   const s=make([b.row,b.bearing,d.inside,.271+d.group])
   for(const [h,{k,t}] of b.lessons.entries()){
     const z=scale(b.axes[k],t)
     teach(s,z,observe(s,z).response!==sign(t)*labels[k],h)
   }
   const old=gains(s,b.axes),[m,w]=initial(s)
   const q=wire(s,'radio',options),p=propose(s,j,q.msg)
   assert.equal(+!!p,+csv[i].split(',')[col])
   if(!p)continue
   assert(q.confirm()&&q.record().ticks===325)
   s.T=p.T
   advanceAll(s,4096)
   const L=labels.map((v,k)=>k===j?-v:v)
   assert([-5,0,5].every(t=>yes(signs(s,b.axes,L,t))))
   const edges=recover(m,abs(w)/2,.5)
   assert(edges)
   const two=k=>extraPair('fixed',rows[2*i+k],0).pair
   const refs=[two(0),two(1)]
   const rand=rngFor(4532100+fresh*10000+i),rotation=()=>2*PI*rand()-PI
   const turns=Array.from({length:5},()=>[rotation(),rotation()])
   out.push({i,group:d.group,bank,s,refs,turns,slip:(i%2?1:-1)*D*(50+29*rand()),
      axes:b.axes,L,labels,edges,old,j,expected:gains(s,b.axes),w,m,word:payload(s.inner)})
 }
 assert.equal(out.length,fresh?414:438)
 return out
}
function attached(s,refs,arm){
 const main=[s.pair,s.inner]
 const drift=arm==='referenceSlip',localOnly=['local','referenceSlip','anchorSlip'].includes(arm)
 const graft=localOnly||arm==='twoExtra'
 const common=arm.startsWith('absolute')
 const separate=arm==='separate'
 const extra=separate?refs.flat():graft?refs.map(p=>p[0]):[]
 const read=i=>common?P.angle(main[i][1]):local(separate?refs[i]:graft?[extra[i],main[i][1]]:main[i])
 function step(i,t){
   if(common){for(const f of main[i])move(f,t)}
   else move(separate?refs[i][0]:graft?extra[i]:main[i][0],t)
 }
 function gain(i){
   const [a,b]=main[i]
   if(arm==='counter'){
     const slot=(a.counter-b.counter+12)%12
     assert(slot<11)
     return (slot-5)/5
   }
   return Math.log(P.norm(a)/P.norm(b))/.1
 }
 function write(i,q){
   const [a,b]=main[i]
   if(arm==='counter')a.counter=(b.counter+5+Math.round(5*Q(q)))%12
   else P.transform(a,'scale',Math.exp(.1*q)*P.norm(b)/P.norm(a)-1)
 }
 const finite=arm==='counter'||arm==='radial'
 const theta=h=>localOnly?read(+(h<0)):read(0)+h*read(1)
 const score=h=>finite?gain(+(h<0)):cos(theta(h))
 const scores=()=>[score(1),score(-1)]
 function setup(){
   if(arm==='inPlace')return
   if(finite){write(0,0);write(1,0);return}
   step(0,PI/2-read(0))
   step(1,(localOnly?PI/2:0)-read(1))
 }
 function learn(h,y){
   if(finite){write(+(h<0),(7*score(h)+y)/8);return}
   const q=theta(h),goal=(7*cos(q)+y)/8
   const d=wrap(acos(min(1,max(-1,goal)))-q)
   if(localOnly)step(+(h<0),d)
   else{step(0,d/2);step(1,h*d/2)}
 }
 function disturb(turns,k){
   if(arm==='absoluteStill')return
   for(const [j,pair] of main.entries()){
     for(const f of pair)move(f,turns[j])
     if(graft)move(extra[j],turns[j])
     if(separate)for(const f of refs[j])move(f,turns[j])
   }
   if(k===2&&drift)move(extra[0],5*D)
   if(k===2&&arm==='anchorSlip')move(s.pair[1],5*D)
 }
 const extraTicks=n=>{if(extra.length)advance({pair:extra},n)}
 return {setup,learn,scores,disturb,extraTicks,faces:4+extra.length}
}
// Run the undo on a disposable copy so it cannot change later measurements.
function undo(x,arm,target,fault){
 const {s,refs}=structuredClone({s:x.s,refs:x.refs})
 const z=attached(s,refs,arm)
 if(fault)move(s.pair[0],x.slip)
 const radio=wire(s,'radio',options)
 const delta=fault?estimate(bearing(s),s.T,radio.msg?.tag):0
 const plan=delta==null?null:propose({...s,pair:[P.copy(s.pair[0]),s.pair[1]].map((f,i)=>{
   if(i===0)move(f,-delta)
   return f
 })},x.j,radio.msg,true)
 const accepted=!!plan&&radio.confirm()
 z.extraTicks(radio.record().ticks)
 if(accepted){move(s.pair[0],-delta);s.T=plan.T}
 advanceAll(s,4096);z.extraTicks(4096)
 const ok=accepted&&yes(signs(s,x.axes,x.labels))&&distance(gains(s,x.axes).slice(0,2),x.old.slice(0,2))<tol
 return {undo:+ok,attempt:+accepted,score:+(distance(z.scores(),target)<tol),ticks:radio.record().ticks+4096}
}
function test(x,arm){
 const s=x.s,z=attached(s,x.refs,arm),data=[]
 const target=arm==='inPlace'?z.scores():[0,0]
 const real=target.slice()
 const outcomes=[[1,1],[-1,-1],[1,-1],[-1,1]]
 const audit=()=>{
   const [m,w]=initial(s),B=recover(m,abs(w)/2,.5)
   const edges=!!B&&B.every((v,i)=>abs(wrap(v-x.edges[i]))<tol)
   const q=signs(s,x.axes,x.L)
   return {edgeLoss:+!edges,wordChange:+(payload(s.inner)!==x.word),signLoss:+!yes(q),protectedLoss:+!yes(q.slice(2)),
    guardLoss:+![-5,0,5].every(t=>yes(signs(s,x.axes,x.L,t))),
    primaryLoss:+(distance(gains(s,x.axes).slice(0,2),x.expected.slice(0,2))>=tol),
    scoreLoss:+(distance(z.scores(),target)>=tol),maxScoreError:distance(z.scores(),target),
    maxOuterShift:abs(wrap(m-x.m))/D,maxInnerShift:abs(wrap(w-x.w))/D}
 }
 for(let k=0;k<=outcomes.length;k++){
   let otherMove=0
   if(k===0)z.setup()
   else{
     const [h,y]=outcomes[k-1],j=+(h<0),old=z.scores()
     real[j]=(7*real[j]+y)/8
     target[j]=arm==='counter'?Q((7*target[j]+y)/8):real[j]
     z.learn(h,y)
     otherMove=abs(z.scores()[1-j]-old[1-j])
   }
   const immediate=audit()
   z.disturb(x.turns[k],k)
   const before=z.scores()
   advanceAll(s,4096);z.extraTicks(4096)
   const post=audit(),maxContinuousError=distance(z.scores(),real),maxHoldDrift=distance(z.scores(),before)
   const r=undo(x,arm,target,false),u=k===4?undo(x,arm,target,true):null
   data.push({arm,bank:x.bank,i:x.i,group:x.group,k,faces:z.faces,
     immediateEdges:immediate.edgeLoss,immediateSign:immediate.signLoss,immediateGuard:immediate.guardLoss,
     immediatePrimary:immediate.primaryLoss,immediateScore:immediate.scoreLoss,
     ...post,maxContinuousError,maxHoldDrift,otherMax:otherMove,undo:r.undo,attempt:r.attempt,undoScore:r.score,
     undoTicks:r.ticks,repairN:+!!u,repairUndo:u?.undo??0,repairScore:u?.score??0,repairTicks:u?.ticks??0})
 }
 return data
}
const arms=['counter','radial','reset','inPlace','absoluteStill','absolute','twoExtra','local','referenceSlip','anchorSlip','separate']
if(!isMainThread){
 const {task,bank,arm}=workerData
 parentPort.postMessage(task==='init'?states(bank):bank.flatMap(x=>test(x,arm)))
}else{
 const call=async data=>{const worker=new Worker(new URL(import.meta.url),{workerData:data});const [result]=await once(worker,'message');return result}
 const sets=await Promise.all([false,true].map(bank=>call({task:'init',bank})))
 const jobs=sets.flatMap(bank=>arms.map(arm=>({arm,bank})))
 const n=Number(process.env.NGI_STORAGE_WORKERS??6),parts=[]
 await Promise.all(Array.from({length:n},async()=>{
    while(jobs.length){
      const task=jobs.shift(),a=await call(task)
      parts.push(...a)
      console.log(task.arm,a[0].bank,a.length)
    }
 }))
 const rows=parts.sort((a,b)=>arms.indexOf(a.arm)-arms.indexOf(b.arm)||a.bank.localeCompare(b.bank)||a.i-b.i||a.k-b.k)
 const out=[]
 for(const arm of arms)for(const k of [0,1,2,3,4]){
   const f=rows.filter(q=>q.k===k&&q.arm===arm),t={arm,k,faces:f[0].faces,n:f.length}
   for(const key of Object.keys(f[0]).slice(6)){
    const values=f.map(q=>q[key])
    t[key]=/max/i.test(key)?max(...values):values.reduce((a,b)=>a+b,0)
   }
   assert.equal(t.n,852)
   assert((arm==='radial'||t.maxHoldDrift<tol)&&t.otherMax<tol)
   if(['twoExtra','local','separate','absoluteStill','counter'].includes(arm)){
     for(const key of ['immediateEdges','immediateSign','immediateGuard','immediatePrimary','immediateScore','edgeLoss','wordChange','signLoss','guardLoss','primaryLoss','scoreLoss'])assert.equal(t[key],0,arm+' '+key)
     assert(t.undo===852&&t.undoScore===852)
     assert.equal(t.repairUndo,t.repairN);assert.equal(t.repairScore,t.repairN)
   }
   out.push(t)
 }
 const folder=process.env.NGI_STORAGE_OUT||'.';mkdirSync(folder,{recursive:true})
 for(const [name,table] of Object.entries({events:rows,summary:out})){
   const csv=[Object.keys(table[0]),...table.map(q=>Object.values(q))].map(r=>r.join(',')).join('\n')+'\n'
   writeFileSync(folder+'/'+name+'.csv',csv)
 }
 console.table(out.filter(t=>t.k===4||t.k===1).map(({arm,k,scoreLoss,edgeLoss,guardLoss,protectedLoss,primaryLoss,undo,repairUndo})=>({arm,k,scoreLoss,edgeLoss,guardLoss,protectedLoss,primaryLoss,undo,repairUndo})))
}
