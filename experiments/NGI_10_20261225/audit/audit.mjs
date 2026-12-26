// Standalone NGI 10 audit. The raw records are read-only. Run with no arguments.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {createHash} from 'node:crypto'
import {landscape,situation} from '../../NGI_09_20261225/world.mjs'
import {learner} from '../../NGI_09_20261225/learner.mjs'
import {rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
const {abs,max,min,round}=Math, tol=1e-12
const here=name=>new URL(name,import.meta.url)
const verify=process.env.TEN_AUDIT_VERIFY==='1'
function emit(name,data){
 if(verify)assert(readFileSync(here(name)).equals(Buffer.from(data)),name+' differs')
 else writeFileSync(here(name),data)
}
const hash=b=>createHash('sha256').update(b).digest('hex')
const spring=x=>round(255*(1+x))/255-1
const surprise=(x,b)=>(1-x*b)/2>.6+tol
const direct=x=>x
const threshold=.2+2*tol
const fourStart=(1+threshold)*(8/7)**3-1
const afterFour=2*(7/8)**4-1
const springEdge=51.5/255
function run(x,read,drift=0,skip=false){
 const steps=[]
 for(let i=0;i<6;i++){
  const v=read(x),hit=surprise(v,-1)
  steps.push({x,v,hit})
  if(!hit)break
  if(!(skip&&i===0))x=(7*x-1)/8+drift
 }
 return steps
}
const experiments={
 exact:run(1,direct),spring:run(1,spring),
 nearFirst:run(.201,direct),firstMissed:run(.201,spring),
 nearFourth:run(fourStart+.001,direct),fourthMissed:run(fourStart+.001,spring),
 errorAtRead:run(1,x=>min(1,x+.03)),errorAtWrite:run(1,direct,.01),
 missedUpdate:run(1,direct,0,true)
}
const length=z=>z.filter(r=>r.hit).length
assert.deepEqual(Object.values(experiments).map(length),[4,4,1,0,4,3,5,5,5])
for(let j=0;j<=510;j++)for(const b of [-1,1])
 assert.equal(surprise(j/255-1,b),b*(j-255)<=-52)
for(const s of [-1,1])for(const d of [-1,1]){
 assert.equal(surprise(spring(s*(springEdge+d*1e-10)),-s),d>0)
 assert.equal(surprise(s*(threshold+d*1e-10),-s),d>0)
}
const bounds={threshold,fourStart,afterFour,springEdge,
 springFourEdge:(1+springEdge)*(8/7)**3-1,readSlack:.2-afterFour,
 writeFactor:[0,1,2,3].reduce((a,j)=>a+(7/8)**j,0),experiments}
const freshScore=()=>({x:0,streak:0,t:0})
function counts(){
 return {visits:0,checks:0,errors:0,earlyErrors:0,hits:[0,0,0,0],wrong:[0,0,0,0]}
}
function score(g,t,s,cut,rate,before,streak,pay,bad){
 g.visits++;g.checks+=pay;g.errors+=bad
 if(s===1&&t>=cut&&t<cut+16)g.earlyErrors+=bad
 if(streak){
  assert(streak<=4)
  g.hits[streak-1]++
  g.wrong[streak-1]+=+((rate-.5)*before<0)
 }
}
// Independent replay using the chosen road outcome and recommendation for every update.
// Never use a rounded prediction as the next state or an unchosen road for learning.
function replay(file,policies,size){
 const bytes=readFileSync(here('../../NGI_09_20261225/evidence/'+file+'.csv.gz'))
 const lines=gunzipSync(bytes).toString().trimEnd().split('\n')
 const header=lines.shift().split(',')
 const data={},cells={}
 for(const p of policies){
  cells[p]=Array.from({length:size},()=>[freshScore(),freshScore()])
  data[p]={...counts(),maxLogGap:0,minCheckMargin:1,minAlarmMargin:1,pilotCheckDiffs:0,pilotAlarmDiffs:0}
 }
 for(const line of lines){
  const v=line.split(','),p=v[3]
  if(!policies.includes(p))continue
  const f=name=>+v[header.indexOf(name)]
  const g=data[p],t=f('round'),s=f('source'),pair=cells[p][f('h')],z=pair[+(s<0)]
  assert.equal(t,z.t++)
  const x=z.x,q=['relay','rounded'].includes(p)?spring(x):x
  const pay=+(abs(q)<=.32+tol||p!=='uncertain'&&z.streak>0)
  const a=f('delivered'),r=pay?f('checkCue'):q>=-tol?a:-a
  const y=f('success'),b=a*r*(2*y-1)
  const pred=(1+a*r*q)/2,err=y-pred,big=abs(err)>.6+tol
  const bad=+(!!f('better')&&r!==f('better'))
  assert.equal(+!!z.streak,f('alarm'));assert.equal(pay,f('checked'));assert.equal(r,f('chosen'))
  assert.equal(y,f(r===1?'changeSuccess':'staySuccess'));assert.equal(bad,f('wrong'))
  g.pilotCheckDiffs+=+(pay!==+(abs(q)<.32||p!=='uncertain'&&z.streak>0))
  g.pilotAlarmDiffs+=+(big!==(b*q<-.2))
  g.minCheckMargin=min(g.minCheckMargin,abs(abs(q)-.32))
  g.minAlarmMargin=min(g.minAlarmMargin,abs(abs(err)-.6))
  z.streak=big?z.streak+1:0
  z.x=(7*x+b)/8
  g.maxLogGap=max(g.maxLogGap,abs(pred-f('predicted')),abs(err-f('error')),
    abs(z.x-f('updated')),abs(pair[+(s>0)].x-f('other')))
  score(g,t,s,f('changeTime'),f('quality'),x,z.streak,pay,bad)
 }
 for(const p of policies){
  const g=data[p]
  assert.equal(g.visits,size*256);assert(cells[p].flat().every(x=>x.t===128))
  assert(g.maxLogGap<6e-11)
 }
 return {sha256:hash(bytes),data}
}
const archived=replay('surprise',['phase','two','uncertain'],128)
const relay=replay('relay',['relay','rounded'],32)
const {phase,uncertain}=archived.data
assert.deepEqual([phase.checks,phase.errors,phase.earlyErrors],[7072,1444,193])
assert.deepEqual([uncertain.checks,uncertain.errors,uncertain.earlyErrors],[3443,1573,336])
assert.deepEqual(phase.hits,[3985,664,148,34]);assert.deepEqual(phase.wrong,[193,145,83,33])
// Paired hidden branches use the original source with fresh landscape seeds.
// The NGI 09 scalar control 'two' is the unrounded counterpart of 'phase'.
const seed=64130987,size=2048,worlds=['lasting','four','outage','constant']
const out=['history,mode,source,round,cut,xBefore,quality,wrongNow,wrongNextAtSameSign']
const byHistory=['history,mode,visits,checks,errors,earlyErrors,h1,h2,h3,h4,w1,w2,w3,w4']
const summaries={},banks={},witness=[]
for(const mode of worlds){
 summaries[mode]={all:counts(),A:counts(),B:counts(),fourthAtCutPlus3:0,wrongNow:0,wrongNextAtSameSign:0}
 banks[mode]=[]
}
let prefixVisits=0,example=null
for(let h=0;h<size;h++){
 const env=landscape(seed,h),cut=env.first,baseline=[]
 for(const mode of worlds){
  // 'two' is deterministic. Keep the participant identifiers constant across all histories.
  const g=summaries[mode],history=counts(),agent=learner('two',0,0,null,{})
  const states=[freshScore(),freshScore()],window=[]
  for(let i=0;i<256;i++){
   const t=i>>1
   const changed=mode==='lasting'||((mode==='four'||mode==='outage')&&t<cut+4)
   const e=situation(h,env,changed?'surprise':'constant',i),s=e.s,a=e.heard
   // On A's next four visits after the common prefix both choices fail in outage.
   const shutdown=mode==='outage'&&s===1&&t>=cut+4&&t<cut+8
   const z=states[+(s<0)],x=z.x
   const [q,pay,guess,alarm]=agent.offer(s,a)
   assert.equal(q,x);assert.equal(alarm,+!!z.streak)
   const r=pay?e.check:guess,y=+(!shutdown&&e.times[+(r===1)]<6)
   const [pred,err,updated]=agent.outcome(r,y)
   const b=a*r*(2*y-1)
   assert.equal(pred,(1+a*r*x)/2);assert.equal(updated,(7*x+b)/8)
   z.streak=abs(err)>.6+tol?z.streak+1:0
   z.x=updated
   const view=[s,a,q,pay,pay?e.check:null,r,y,updated,z.streak]
   if(s===1&&t>=cut&&t<cut+6)window.push({
    t,advice:a,q,pay,cue:pay?e.check:null,r,y,updated,streak:z.streak,
    graderOnly:{quality:e.quality,outage:shutdown}
   })
   if(mode==='lasting')baseline.push(view)
   else if(t<cut+(mode==='constant'?0:4)||s<0){
    assert(view.every((v,k)=>v===baseline[i][k]))
    if(mode!=='constant'&&t>=cut&&t<cut+4&&s===1)prefixVisits++
   }
   const bad=+(!shutdown&&!e.tie&&r!==e.road)
   for(const log of [history,g.all,s===1?g.A:g.B])
    score(log,t,s,cut,e.quality,x,z.streak,pay,bad)
   if(z.streak===4){
    const wrong=+((e.quality-.5)*x<0)
    const nextChanged=mode==='lasting'||(mode!=='constant'&&t+1<cut+4)
    const nextRow=t===127?null:2*(t+1)+(env.events[2*(t+1)].s===s?0:1)
    const nextEvent=nextRow===null?null:situation(h,env,nextChanged?'surprise':'constant',nextRow)
    if(nextEvent)assert.equal(nextEvent.s,s)
    const next=nextEvent?+((nextEvent.quality-.5)*x<0):''
    out.push([h,mode,s,t,cut,x,e.quality,wrong,next].join(','))
    if(s===1&&t===cut+3){
     if(mode==='lasting'&&example===null)example=h
     g.fourthAtCutPlus3++;g.wrongNow+=wrong;g.wrongNextAtSameSign+=next
    }
   }
  }
  agent.finish()
  if(h===example)witness.push({h,mode,cut,window})
  byHistory.push([h,mode,history.visits,history.checks,history.errors,history.earlyErrors,...history.hits,...history.wrong].join(','))
  banks[mode].push(history)
 }
}
assert.equal(prefixVisits,2*4*size)
assert.equal(summaries.lasting.fourthAtCutPlus3,summaries.four.fourthAtCutPlus3)
assert.equal(witness.length,4)
for(const m of ['lasting','four','outage']){
 const g=summaries[m]
 assert.equal(g.fourthAtCutPlus3,g.wrongNow)
 assert.equal(g.wrongNextAtSameSign,m==='lasting'?g.wrongNow:0)
}
// Resample whole paired histories. Percentile intervals describe simulation variability.
const boot=rngFor(590131),reps=2000,intervals={}
const draws=Object.fromEntries(worlds.map(m=>[m,[]]))
for(let rep=0;rep<reps;rep++){
 const n=[0,0,0,0],w=[0,0,0,0]
 for(let i=0;i<size;i++){
  const h=Math.floor(boot()*size)
  for(let j=0;j<worlds.length;j++){
   const g=banks[worlds[j]][h]
   n[j]+=g.hits[3];w[j]+=g.wrong[3]
  }
 }
 for(const [j,m] of worlds.entries())if(n[j])draws[m].push(w[j]/n[j])
}
for(const m of worlds){
 const d=draws[m].sort((a,b)=>a-b)
 intervals[m]={retained:d.length,low:d[Math.floor(.025*d.length)],high:d[Math.floor(.975*d.length)]}
}
emit('fourth.csv',out.join('\n')+'\n')
emit('histories.csv',byHistory.join('\n')+'\n')
emit('example.json',JSON.stringify(witness,null,2)+'\n')
emit('results.json',JSON.stringify({bounds,archived,relay,seed,size,prefixVisits,summaries,reps,intervals},null,2)+'\n')
console.log(verify?'Evidence matches':'Evidence recorded',prefixVisits,intervals)
