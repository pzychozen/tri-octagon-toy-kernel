// Uncued, common-random-number replay of the hidden switch in NGI 15/16.
// The scheduler sees its own previous measurements, never the requests or truth.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {isMainThread, Worker, parentPort,workerData} from 'node:worker_threads'
import {cal} from './geometry.mjs'
import {P,free,rng,states} from '../NGI_13_20261226/common.mjs'
import {target} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {listen} from '../NGI_14_20261226/relay/decoder.mjs'
import {turn,third,wait,protectedRead,angleChange} from '../NGI_14_20261226/relay/receiver.mjs'
import {encode,decode,request} from '../NGI_10_20261225/angle/clock.mjs'
import {read,put,verifyExit} from '../NGI_15_20261226/guard/prepare.mjs'
import {belief} from '../NGI_15_20261226/prediction/selector.mjs'
const file=s=>new URL(s,import.meta.url)
const bank=JSON.parse(readFileSync(file('../NGI_15_20261226/guard/bank.json')))
const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
const delta=f=>wrap(P.angle(f[3])-P.angle(f[1]))
const store=(f,v,{x,n})=>turn(f,wrap(v*third+(encode(x,n)-Math.PI)/3-delta(f)))
const sense=f=>{
 const [a,b,v,t]=read(f)
 assert(v!==-1)
 return {a,b,v,t,...decode(Math.PI+3*wrap(delta(f)-v*third))}
}
const full=['original','roll','inner30','shift30','flip30','trimmed','center','centerRoll','swapRoll','rollOnly','swap','lowerOff','stagger12','off']
const quota=['original','roll','shift30','flip30','trimmed','centerRoll']
const make=(row,id,trit=false,cap=0)=>{
 const f=row.f.map(P.copy),old=protectedRead(f)
 if(!trit)store(f,2,{x:0,n:0})
 return {f,other:f.filter((_,i)=>i!==2),old,id,trit:+trit,cap,remaining:cap||Infinity,
   H:new Float64Array(13),V:new Float64Array(13),Z:new Float64Array(13),history:[0,0],
   r:{h:row.h,id,trit:+trit,cap,score:0,hit:0,hitRight:0,ticks:0,changes:0,offered:0,
     wrong:0,correct:0,pause:0,falseSwitch:0,switched:0,misvotes:0,votes:0,maskErrors:0}}
}
function schedule(m){
 const p=sense(m.f),{a,b,v,t,x}=p
 const sign=m.trit?t:request(p)?0:Math.sign(x)
 const action=v===2||!sign?6-a-b:[a,b][sign===1?v:1-v]
 const chosen=cal[action][m.id]
 if(m.id!=='stagger12')assert(chosen.changes<=12)
 m.p=p;m.action=action;m.choice=chosen;m.voteCount=[0,0,0];m.opportunities=[0,0,0]
 m.r.changes+=chosen.changes;m.r.offered+=chosen.active
}
function transmit(m,i,prox,noiseX,noiseY,coin,route,sign){
 const {H,V,Z,choice,r}=m,b=m.f[2]
 let truth=0,live=0
 for(let j=0;j<=12;j++){
  H[j]=b.h+noiseX[j];V[j]=b.v+noiseY[j];Z[j]=b.z
  if(j>0&&m.cap){
   // Detector is exactly the listener's per-sample residual, paid before
   // the next tick. It does not inspect the true connection mask.
   const d=H[j-1]-target
   const residual=V[j]-.8*V[j-1]-.05*Z[j]+.3*d
   if(Math.abs(residual+.1*d)<Math.abs(residual))m.remaining--
  }
  if(j===12)break
  // Commit an offer before comparing it with the hidden route.
  const offer=m.remaining>0?choice.mask[i*12+j]:-1
  if(m.remaining>0)live++
  const on=offer===route
  const d=b.h-target
  P.step(b,0,-.30*d-(on?.10*d*prox[j]:0),.8,'Z')
  if(on){r.ticks++;truth|=1<<j}
 }
 const out=listen(H,V,Z,coin,m.history)
 for(const [k,j] of choice.slots[i])if(j<live){
  m.opportunities[k]++;m.voteCount[k]+=(out.bits>>j)&1
 }
 r.maskErrors+=+(out.bits!==truth)
 const right=+(out.answer===sign)
 r.score+=right
 if(truth){r.hit++;r.hitRight+=right}
}
function close(m){
 const {p:{a,b,v,t},opportunities:n,voteCount:h,f}=m
 const d=h[a]*n[b]-h[b]*n[a],w=d===0?2:+(d>0)
 const y=v===2||w===2?0:v===w?1:-1
 wait(m.other,360)
 if(m.trit){
   put(f,4,1,1+Math.max(-1,Math.min(1,t+y)))
   if(v!==w)turn(f,(w-v)*third)
 }else store(f,w,belief(m.p,y))
 assert(angleChange(f,m.old)<1e-9&&f.every(t=>t.m===0))
 return w
}
function grade(m,w,world,previous,t,row){
 const {action,p,r}=m
 assert.equal(p.a,row.a);assert.equal(p.b,row.b)
 if(action>=3)r.pause++
 else if(action===[row.a,row.b][world])r.correct++
 else r.wrong++
 if(t&&action<3&&m.previous<3&&m.previous!==action){
  r.switched++
  if(world===previous)r.falseSwitch++
 }
 if(w!==2){r.votes++;r.misvotes+=+(w!==world)}
 m.previous=action
}
function trial(row){
 const {h,a,b,fav}=row
 const u=rng(19862831+h*49999+3*10000019)
 const gauss=()=>Math.sqrt(-2*Math.log(1-u()))*Math.cos(2*Math.PI*u())
 const source=P.copy(states[0][Math.floor(u()*4)])
 const change=16+Math.floor(u()*9)
 const arms=[...full.map(id=>make(row,id)),...['original','flip30','trimmed','off'].map(id=>make(row,id,true)),
    ...quota.map(id=>make(row,id,false,1500))]
 const ex=new Float64Array(13),ey=new Float64Array(13),prox=new Float64Array(12)
 let world
 for(let t=0;t<40;t++){
  for(const m of arms)schedule(m)
  const prev=world,draw=u()
  if(!t)world=+(draw<.5)
  else if(draw<(t>=change?1:.10))world=1-world
  for(let i=0;i<30;i++){
   const z=u(),route=z<.5?fav:z<.55?[a,b][world]:[b,a][world]
   u() // burst coin
   const sign=u()<.5?-1:1,coin=u()<.5?-1:1
   u() // loss coin
   P.transform(source,'scale',.01*sign)
   for(let j=0;j<12;j++){prox[j]=P.gate(source.h);free(source,'Z')}
   for(let j=0;j<13;j++){ex[j]=1e-9*gauss();ey[j]=1e-9*gauss()}
   for(const m of arms)transmit(m,i,prox,ex,ey,coin,route,sign)
  }
  for(const m of arms)grade(m,close(m),world,prev,t,row)
 }
 return arms.map(m=>{
  const {f,r}=m
  const x=sense(f)
  wait(f,4096)
  const y=sense(f)
  for(const k of ['a','b','v',m.trit?'t':'n'])assert.equal(x[k],y[k])
  if(!m.trit)assert(Math.abs(x.x-y.x)<1e-9)
  assert.equal(r.maskErrors,0)
  assert.equal(r.wrong+r.correct+r.pause,40)
  if(m.cap)assert.equal(r.ticks,m.cap)
  assert(verifyExit(h,f))
  return {...r,hold:1,undo:1}
 })
}
if(!isMainThread){
 const {id,n,count}=workerData
 parentPort.postMessage(bank.slice(0,count).filter((_,i)=>i%n===id).flatMap(trial))
}else{
 const count=+(process.env.MIRROR_N||192),n=Math.min(6,count)
 const run=id=>new Promise((resolve,reject)=>{
   const w=new Worker(file('trial.mjs'),{workerData:{id,n,count}})
   w.once('message',resolve);w.once('error',reject)
 })
 const rows=(await Promise.all(Array.from({length:n},(_,j)=>run(j)))).flat().sort((a,b)=>a.h-b.h)
 const keys=Object.keys(rows[0])
 const output=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 if(count===192){
   if(process.env.MIRROR_CHECK)assert.equal(output===readFileSync(file('histories.csv'),'utf8').replaceAll('\r',''),true)
   else writeFileSync(file('histories.csv'),output)
 }
 console.log(count,'histories,',rows.length,'strict holds and undo checks',new Date().toISOString())
}
