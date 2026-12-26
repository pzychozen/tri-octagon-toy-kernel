// Exercise the original active controllers against archived visit tapes.
// The examiner supplies only the original cue, advice, probe and delivered
// feedback at the designated time. A mismatch aborts before feeding its outcome.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
import {rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {local,wrap} from '../../NGI_08_20261225/reader.mjs'
import {decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {machine} from '../../NGI_10_20261225/trial/register.mjs'
import {live} from '../../NGI_11_20261226/guard/clock.mjs'
import {read,write,base,reference,guard,edit} from './guard.mjs'
const {PI,abs,max}=Math
function load(directory,mode){
  const lines=gunzipSync(readFileSync(new URL('../../'+directory+'/events.csv.gz',import.meta.url))).toString().trim().split(/\r?\n/)
  const names=lines.shift().split(',')
  return Object.groupBy(lines.filter(line=>line.includes(mode+',')).map(line=>Object.fromEntries(line.split(',').map((x,i)=>[names[i],+x]))),r=>r.h)
}
const sources={inspector:load('NGI_11_20261226/guard','ongoing'),voting:load('NGI_10_20261225/trial','both')}
// Joint writes use the old local group-turn hooks in the public interfaces.
// A second phase trit is carried by the inner group in this arm.
function play(layout,h,tape,digital=false){
  const {s,goal:g}=base(6*h)
  reference(s,g)
  const inspector=layout==='inspector',cost=new Proxy({},{get:(o,k)=>o[k]??0})
  edit(s,g.j,false,()=>{})
  const ctl=inspector?live(s,h,cost,{}):machine(s,h,cost)
  if(inspector)ctl.prepare({x:0,n:0})
  const spin=(outer,inner)=>inspector?ctl.spin(inner,outer):ctl.spin(outer,inner)
  const inner=()=>read({pair:s.inner})[0]
  const counter=f=>(f.counter-s.pair[1].counter+12)%3
  const shift=(f,n)=>{const d=4*((n-counter(f)+3)%3); f.counter=(f.counter+d)%12;return d}
  const trits=()=>digital?[counter(ctl.extra[2]),counter(s.pair[0]),0]:[...read(s),inner()]
  const rng=rngFor(inspector?834701+h:3110994+71*h),angle=()=>(2*rng()-1)*PI
  const fields=()=>[local(s.pair),local(s.inner),...(inspector?[0,1,2].map(ctl.read):[ctl.outer(),ctl.read(0).x,ctl.read(1).x])]
  const result=[]
  for(const [t,r] of tape.entries()){
    const [p,c,i]=[t%3,Math.floor(t/3)%3,digital?0:Math.floor(t/9)%3]
    const x=digital?{deg:0,ticks:shift(s.pair[0],c),shift6:shift(ctl.extra[2],p)}:write(s,[p,c],q=>spin(q,0))
    const deg1=digital?0:120*((i-inner()+4)%3-1)
    if(deg1)spin(0,deg1*PI/180)
    assert.deepEqual(trits(),[p,c,i])
    const {k,advice:a,cue,y}=r
    if(inspector){
      const check=ctl.offer(k,a,r.probe)
      assert.equal(+check.paid,r.paid)
      const choice=check.accept(check.paid?cue:null)
      assert.equal(choice.route,r.route)
      const expected=choice.finish(y)
      assert.equal(expected.word,r.word)
      assert.equal(expected.received,r.received)
      assert.equal(+expected.ask,r.invite)
      assert.equal(expected.b2,r.returned)
    }else{
      const check=ctl.start(k,a)
      assert.equal(+check.ask,r.check)
      const choice=check.act(check.ask?cue:null)
      assert.equal(choice.r,r.route)
      const expected=choice.observe(y)
      assert.equal(expected.w,r.word)
      assert.equal(expected.heard,r.heard)
    }
    assert.deepEqual(trits(),[p,c,i])
    guard(s,g)
    // Both earlier controller tests spun the groups by fresh independent
    // random angles before every hold. Reapply exactly those turns.
    const before=fields()
    const u=angle(),v=angle()
    ctl.spin(u,v)
    ctl.wait(4096)
    const [a1,b1,d1]=trits()
    assert.equal(b1,c)
    const after=fields(),dist=max(...before.map((x,j)=>abs(wrap(x-after[j]))))
    assert(dist<1e-9)
    const phase=inspector?decode(ctl.read(k)):ctl.read(k)
    assert(abs(phase.x-(inspector?r.liveAfter:r.x1))<1e-9)
    assert.equal(phase.n,inspector?r.count:r.n1)
    if(inspector)assert(abs(wrap(ctl.read(2)-r.angleAfter))<1e-9)
    else{
      assert.equal(phase.j,r.j1)
      assert.equal(ctl.slots()[k],r.z1)
    }
    guard(s,g)
    result.push({layout,h,t,k,digital:+digital,p,c,i,deg:x.deg,shift:x.ticks,shift6:x.shift6??0,deg1,outer:inspector?v:u,inner:inspector?u:v,
      phaseAfter:digital?null:a1,counter6After:digital?a1:null,counterAfter:b1,innerAfter:d1,stable:+(p===a1&&i===d1),dist})
  }
  const last=trits(),prior=fields()
  edit(s,g.j,true,inspector?ctl.advanceAux:ctl.tick)
  assert.deepEqual(last,trits())
  guard(s,g,true)
  const post=fields()
  assert(prior.every((x,j)=>abs(wrap(x-post[j]))<1e-9))
  return result
}
const rows=[],stats={}
for(const [layout,source] of Object.entries(sources)){
  const data=Object.entries(source).flatMap(([h,events])=>play(layout,+h,events))
  const sum=f=>data.filter(f).length
  stats[layout]={histories:Object.keys(source).length,visits:data.length,
    checkedBeforeTurn:data.length,outerCorrect:sum(r=>r.p===r.phaseAfter),innerCorrect:sum(r=>r.i===r.innerAfter),
    bothCorrect:sum(r=>r.stable),counterCorrect:sum(r=>r.c===r.counterAfter),maxOldChange:max(...data.map(r=>r.dist))}
  rows.push(...data)
  if(layout==='inspector'){
    const second=Object.entries(source).flatMap(([h,events])=>play(layout,+h,events,true))
    assert(second.every(r=>r.stable&&r.counterAfter===r.c))
    stats.twoCounters={histories:Object.keys(source).length,visits:second.length,checkedBeforeTurn:second.length,
      bothCorrect:second.length,labels:new Set(second.map(r=>r.p*3+r.c)).size,maxOldChange:max(...second.map(r=>r.dist))}
    rows.push(...second)
  }
}
const keys=Object.keys(rows[0])
assert(rows.every(row=>keys.every(k=>row[k]!==undefined)))
for(const [name,data] of [['legacy.csv.gz',gzipSync([keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(',')),''].join('\n'))],
                           ['legacy.json',Buffer.from(JSON.stringify(stats,null,2)+'\n')]]){
  const path=new URL(name,import.meta.url)
  if(process.env.GUARD14_WRITE==='1')writeFileSync(path,data)
  else assert(readFileSync(path).equals(data),name)
}
console.table(stats)
