// Exercise the original active controllers against archived visit tapes.
// The examiner supplies only the original cue, advice, probe and delivered
// feedback at the designated time. A mismatch aborts before feeding its outcome.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
import {rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {local,wrap} from '../../NGI_08_20261225/reader.mjs'
import {decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {machine} from './voting.mjs'
import {live} from '../../NGI_11_20261226/guard/clock.mjs'
import {base,reference,guard,edit} from '../../NGI_14_20261226/guard/guard.mjs'
import {read,replace,faces} from './prepare.mjs'
import {protectedRead,angleChange} from '../../NGI_14_20261226/relay/receiver.mjs'
// Static instrumented copy of the NGI 10 voting controller. Expose its three
// private face references for write access. Reject any algorithm difference.
const source=p=>readFileSync(new URL(p,import.meta.url),'utf8').replaceAll('\r','').trimEnd()
assert.equal(source('./voting.mjs'),source('../../NGI_10_20261225/trial/register.mjs')
 .replace('../angle/packet.mjs','../../NGI_10_20261225/angle/packet.mjs')
 .replace('return {wait,tick,start,spin,read:','return {extra,wait,tick,start,spin,read:'))
const {PI,abs,max}=Math
function load(directory,mode){
  const lines=gunzipSync(readFileSync(new URL('../../'+directory+'/events.csv.gz',import.meta.url))).toString().trim().split(/\r?\n/)
  const names=lines.shift().split(',')
  return Object.groupBy(lines.filter(line=>line.includes(mode+',')).map(line=>Object.fromEntries(line.split(',').map((x,i)=>[names[i],+x]))),r=>r.h)
}
const sources={inspector:load('NGI_11_20261226/guard','ongoing'),voting:load('NGI_10_20261225/trial','both')}
// The examiner imposes all 81 four-trit combinations in sequence.
function play(layout,h,tape,common){
  const {s,goal:g}=base(6*h)
  reference(s,g)
  const inspector=layout==='inspector',cost=new Proxy({},{get:(o,k)=>o[k]??0})
  edit(s,g.j,false,()=>{})
  const ctl=inspector?live(s,h,cost,{}):machine(s,h,cost)
  if(inspector)ctl.prepare({x:0,n:0})
  s.extra=ctl.extra
  const f=faces(s),trits=()=>read(f)
  const rng=rngFor(inspector?834701+h:3110994+71*h),angle=()=>(2*rng()-1)*PI
  const fields=()=>[local(s.pair),local(s.inner),...(inspector?[0,1,2].map(ctl.read):[ctl.outer(),ctl.read(0).x,ctl.read(1).x])]
  const result=[]
  for(const [t,r] of tape.entries()){
    const request=[t%3,Math.floor(t/3)%3,Math.floor(t/9)%3,Math.floor(t/27)%3-1]
    const gaps=protectedRead(f)
    const delta=replace(f,request)
    const change=angleChange(f,gaps)
    assert(change<1e-9)
    assert.deepEqual(trits(),request)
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
    assert.deepEqual(trits(),request)
    guard(s,g)
    const before=fields(),u=angle(),w=angle(),v=common?u:w
    ctl.spin(u,v)
    ctl.wait(4096)
    const [p,c,i,m]=request,[a1,b1,d1,m1]=trits()
    assert(a1===p&&b1===c&&m1===m)
    if(common)assert.equal(d1,i)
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
    result.push({layout,h,t,k,common:+common,p,c,i,m,...delta,outer:inspector?v:u,inner:inspector?u:v,
      a1,b1,d1,m1,stable:+(i===d1),change,dist})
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
for(const [layout,source] of Object.entries(sources))for(const common of [true,false]){
  const data=Object.entries(source).flatMap(([h,events])=>play(layout,+h,events,common))
  const sum=f=>data.filter(f).length
  stats[layout+(common?'Common':'Independent')]={histories:Object.keys(source).length,visits:data.length,
    labels:new Set(data.map(r=>[r.p,r.c,r.i,r.m].join(','))).size,
    allCountersCorrect:sum(r=>r.p===r.a1&&r.c===r.b1&&r.m===r.m1),
    voteCorrect:sum(r=>r.stable),maxOldChange:max(...data.map(r=>r.dist)),maxWriteChange:max(...data.map(r=>r.change))}
  rows.push(...data)
}
const keys=Object.keys(rows[0])
assert(rows.every(row=>keys.every(k=>row[k]!==undefined)))
const csv=[keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(',')),''].join('\n')
for(const [name,data] of [['legacy.csv.gz',csv],['legacy.json',JSON.stringify(stats,null,2)+'\n']]){
  const path=new URL(name,import.meta.url),z=name.endsWith('.gz')
  if(process.env.GUARD15_WRITE==='1')writeFileSync(path,z?gzipSync(data):data)
  else assert((z?gunzipSync(readFileSync(path)).toString():source('./'+name)+'\n')===data,name)
}
console.table(stats)
