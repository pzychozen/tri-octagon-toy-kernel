// Version 1. Forecast is frozen before the environment draws the next world.
import assert from 'node:assert/strict'
import {P,free,rng,states,list} from '../../NGI_13_20261226/common.mjs'
import {target} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {turn,wait} from '../../NGI_14_20261226/relay/receiver.mjs'
import {put,verifyExit} from '../guard/prepare.mjs'
import {selector,maskOf} from './selector.mjs'

const full=['favorite','one','uniform','trit','scalarTrit','doubt','scalarDoubt','strict','noAlarm',
            'follow','reverse','rate','address','addressDoubt','cue']
const short=['favorite','trit','doubt','strict','address','addressDoubt','cue']
export const regimes=[
  {name:'repeat',p:.10},{name:'alternate',p:1},{name:'iid',p:.50},
  {name:'switch',p:.10},{name:'return',p:.10,T:96},
  {name:'weak',p:.10,fav:.52,rare:.12,short:true},
  {name:'different',p:.10,fav:.35,short:true},
  {name:'equal',p:.10,short:true},
  ...['burst','loss','miss','noise','drift','lag'].map(name=>({name,p:.10,short:true})),
  {name:'blindA',p:0,T:41,blind:true,short:true},{name:'blindB',p:0,T:41,blind:true,short:true}
]
// Grader-owned arrays. A receiver receives only measurements, a public
// tie-breaking coin, and the clock index inside a scheduled turn.
function arm(k,f){
  return {s:selector(k,f),H:new Float64Array(13),V:new Float64Array(13),Z:new Float64Array(13),
    score:0,right:0,wrong:0,abstain:0,maskFaults:0,wordFaults:0,votes:0,correctVotes:0,
    contacts:0,alarm:0,trace:[],signature:[]}
}
function predict(u,p){
  u.choice=p
  u.mask=maskOf(p.action)
  u.before=u.score
  if(p.n>=2&&p.v!==2&&Math.abs(p.x)>.32+1e-12)u.alarm++
}
function deliver(u,i,route,prox,ex,ey,sigma,coin,lost,sign,blind){
  const {s,H,V,Z,mask}=u,b=s.b
  let contact=0
  for(let j=0;j<=12;j++){
    H[j]=b.h+sigma*ex[j];V[j]=b.v+sigma*ey[j];Z[j]=b.z
    if(j===12)break
    const h=b.h-target
    const on=!lost&&mask[i*12+j]===route
    contact|=(+on)<<j
    P.step(b,0,-.30*h-(on ? .10*h*prox[j] : 0),.8,'Z')
  }
  const {answer,bits}=s.observe(i,H,V,Z,coin)
  u.score+=+(answer===sign)
  u.contacts+=+(contact!==0)
  u.maskFaults+=+(bits!==contact)
  if(blind)u.signature.push(bits)
}
function shadow(u,z){
  const a=u.choice,b=z.choice
  assert.equal(a.action,b.action)
  assert.equal(a.v,b.v)
  if(u.s.kind==='trit')assert.equal(a.t,b.t)
  else{
    assert.equal(a.n,b.n)
    assert(Math.abs(a.x-b.x)<1e-9)
  }
}
function finish(u,counts,a,b,world,t,offset,blind){
  const {s,choice:p}=u
  const w=s.addresses?s.addresses(counts):s.close()
  const right=p.action===[a,b][world],neutral=p.action>=3
  u.right+=+right
  u.abstain+=+neutral
  u.wrong+=+(!right&&!neutral)
  u.wordFaults+=+(p.a!==a||p.b!==b)
  u.votes+=+(w!==2)
  u.correctVotes+=+(w===world)
  if(blind)u.signature.push(p.action,w)
  const guess=s.kind==='doubt'||s.kind==='trit'||s.kind==='strict'||s.kind.startsWith('address')
  if(offset!==null&&guess)
    u.trace.push({t,offset,d:p.d,w,right:+right,neutral:+neutral,n:u.score-u.before})
}
export function trial(row,r,idx){
  const {h,a,fav}=row,{name,p,T=40,blind=false}=r
  const b=name==='equal'?a:row.b,labels=[a,b]
  const f=row.f.map(P.copy)
  if(name==='equal')put(f,2,3,a)
  const u=rng(19862831+h*49999+(blind?93:idx)*10000019)
  const gauss=()=>Math.sqrt(-2*Math.log(1-u()))*Math.cos(2*Math.PI*u())
  const source=P.copy(states[0][Math.floor(u()*4)])
  const kinds=r.short?short:full
  const arms=kinds.map(k=>arm(k,f))
  const change=16+Math.floor(u()*9)
  const ex=new Float64Array(13),ey=new Float64Array(13),prox=new Float64Array(12)
  let world,previous=0
  for(let t=0;t<T;t++){
    for(const m of arms){
      if(t===change&&name==='lag'&&m.s.f){
        const q=m.s.f[6]
        q.counter=(q.counter+11)%12
      }
      if(t&&name==='drift'&&m.s.f)turn(m.s.f,11.9*Math.PI/180)
      if(m.s.choose)predict(m,m.s.choose())
    }
    if(!r.short){
      shadow(arms[3],arms[4])
      shadow(arms[5],arms[6])
    }
    const flip=name==='return'?(t<32?.10:t<64?.5:1):name==='switch'&&t>=change?1:p
    const draw=u()
    if(blind)world=+(name==='blindB')
    else if(!t)world=+(draw<.5)
    else if(draw<flip)world=1-world
    const cue=arms.at(-1)
    predict(cue,cue.s.cue(world))
    const counts=[0,0,0]
    for(let i=0;i<30;i++){
      const z=u(),common=r.fav??.5
      let route=z<common?fav:z<common+(r.rare??.05)?labels[world]:(name==='equal'?row.b:labels[1-world])
      // Withhold only the excess (.40) on the busier secondary link,
      // leaving .50/.05/.05 delivered identically to both hidden worlds.
      if(blind)route=z<.5?fav:z<.55?a:z<.60?b:labels[1-world]
      if(u()<.75&&name==='burst'&&(i||t))route=previous
      previous=route
      counts[route]++
      const sign=u()<.5?-1:1,coin=u()<.5?-1:1
      const loss=u()
      const lost=(blind&&t<40&&z>=.60)||(name==='miss'&&loss<.25)||(name==='loss'&&route===a&&loss<.90)
      // Heteroscedastic route noise is a fault injected by the grader.
      const sigma=name==='noise'&&route===a?1e-5:1e-9
      P.transform(source,'scale',.01*sign)
      for(let j=0;j<12;j++){prox[j]=P.gate(source.h);free(source,'Z')}
      for(let j=0;j<13;j++){ex[j]=gauss();ey[j]=gauss()}
      for(const m of arms)deliver(m,i,route,prox,ex,ey,sigma,coin,lost,sign,blind&&t<40)
    }
    const offset=name==='switch'?t-change:name==='return'?t-(t<64?32:64):null
    for(const m of arms){
      if(blind&&t===40)m.signature.push(m.choice.action)
      finish(m,counts,a,b,world,t,offset,blind&&t<40)
    }
  }
  return arms.map(m=>{
    const {s,score,right,wrong,abstain,maskFaults,wordFaults,votes,correctVotes,contacts,alarm,trace,signature}=m
    assert.equal(right+wrong+abstain,T)
    assert(name==='lag'||wordFaults===0)
    if(!r.short)assert.equal(maskFaults,0)
    const undo=+(s.f&&name==='switch'?verifyExit(h,s.f):false)
    let held=0,holdError=0
    if(name==='return'&&s.kind==='doubt'){
      const before=s.current()
      wait(s.f,4096)
      const after=s.current()
      for(const key of ['a','b','v','n'])assert.equal(before[key],after[key])
      holdError=Math.abs(before.x-after.x)
      assert(holdError<1e-9)
      held=1
    }
    const matched=s.kind==='trit'?'scalarTrit':'scalarDoubt'
    const difference=s.f&&!r.short?score-arms.find(z=>z.s.kind===matched).score:null
    if(difference!==null)assert.equal(difference,0)
    return {name,h,kind:s.kind,T,score,held,holdError,right,wrong,abstain,maskFaults,wordFaults,votes,correctVotes,
      contacts,alarm,undo,difference,drift:s.drift(),trace,signature}
  })
}
export function study(row){
  const blocks=regimes.map((r,i)=>trial(row,r,i))
  for(const key of ['favorite','trit','doubt','strict']){
    const [A,B]=blocks.slice(-2).map(b=>b.find(z=>z.kind===key))
    assert.deepEqual(A.signature,B.signature)
    assert.equal(A.signature.length,40*32+1)
  }
  const [a,b]=blocks.slice(-2).map(r=>r.find(z=>z.kind==='cue').signature.at(-1))
  assert.notEqual(a,b)
  return blocks.flat().map(({signature,...z})=>z)
}
