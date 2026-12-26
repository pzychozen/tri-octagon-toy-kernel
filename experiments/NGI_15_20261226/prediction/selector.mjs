// Pure local interface. No address, context, sender, sign or score input in
// spring selectors. Explicit address and cue controls have distinct methods.
import assert from 'node:assert/strict'
import {P,label,list,zero} from '../../NGI_13_20261226/common.mjs'
import {planes} from '../../NGI_13_20261226/stream/wire.mjs'
import {turn,third,wait,protectedRead,angleChange} from '../../NGI_14_20261226/relay/receiver.mjs'
import {listen} from '../../NGI_14_20261226/relay/decoder.mjs'
import {encode,decode,request} from '../../NGI_10_20261225/angle/clock.mjs'
import {read,put} from '../guard/prepare.mjs'

const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
const delta=f=>wrap(P.angle(f[3])-P.angle(f[1]))
const bounded=x=>Math.max(-1,Math.min(1,x))
const cal=list(7,k=>{
  const mask=planes(k===6?zero:label(k%3).map(x=>k<3?-x:x))
  const count=[0,0,0]
  const slot=list(30,i=>{
    const data=mask.subarray(i*12,i*12+12)
    const j=data.findIndex(k=>k>=0)
    if(j<0)return null
    const k=data[j]
    assert(data.every(e=>e<0||e===k))
    count[k]++
    return {k,j}
  })
  assert(count.every(n=>n>0))
  return {mask,count,slot}
})
export const openings=cal.map(c=>c.count)
export const maskOf=k=>cal[k].mask
const vote=(hits,n,a,b)=>{
  const d=hits[a]*n[b]-hits[b]*n[a]
  return d===0?2:+(d>0)
}
// NGI 16. New continuous slot inside each NGI 15 last-vote sector.
// Replace the prior angular offset on enrollment. Preserve its vote sector.
function writeInner(f,v,x,n){
  const angle=v*third+(encode(x,n)-Math.PI)/3
  turn(f,wrap(angle-delta(f)))
}
function sense(f,v){
  return decode(Math.PI+3*wrap(delta(f)-v*third))
}
export function belief({x,n},y){
  if(!y)return {x,n}
  return {x:(7*x+y)/8,n:x*y<-.20-2e-12?(n+1)%4:0}
}
const strict=p=>request(p)||Math.abs(p.x)<=.50+1e-12
export const geometric=k=>k==='trit'||k==='doubt'
export function selector(kind,initial){
  const geo=geometric(kind)
  const usesDoubt=['doubt','scalarDoubt','addressDoubt','strict','noAlarm'].includes(kind)
  const f=geo?initial.map(P.copy):null
  const others=geo?f.filter((_,j)=>j!==2):null
  const old=geo?protectedRead(f):null
  // Scalar controls are granted the same learned labels at the service boundary.
  const fixed=geo?null:read(initial).slice(0,2)
  let state=geo?null:{v:2,t:0,x:0,n:0}
  if(kind==='doubt')writeInner(f,2,0,0)
  let schedule,hits,drift=0
  const history=[0,0],rate=[-1/3,-1/3]
  function current(){
    if(!geo)return {a:fixed[0],b:fixed[1],...state}
    const [a,b,v,t]=read(f)
    assert(v!==-1)
    return {a,b,v,t,...(usesDoubt?sense(f,v):{x:0,n:0})}
  }
  function decide(world){
    const p=current(),{a,b,v}=p
    let d=p.t
    if(usesDoubt){
      const hold=kind==='strict'?strict(p):kind==='noAlarm'?Math.abs(p.x)<=.32+1e-12:request(p)
      d=hold?0:Math.sign(p.x)
    }
    if(kind==='follow')d=1
    if(kind==='reverse')d=-1
    if(kind==='rate')d=Math.max(...rate)<=0?0:Math.sign(rate[0]-rate[1])
    if(kind==='favorite'||v===2)d=0
    const action=kind==='cue'?[a,b][world]:kind==='uniform'?6:
      kind==='one'||a===b?a:d===0?6-a-b:[a,b][d===1?v:1-v]
    schedule=cal[action]
    hits=[0,0,0]
    return {action,d,...p}
  }
  function observe(i,H,V,Z,coin){
    const out=listen(H,V,Z,coin,history)
    const s=schedule.slot[i]
    if(s)hits[s.k]+=(out.bits>>s.j)&1
    return out
  }
  function finish(counts){
    if(geo)wait(others,360)
    const p=current(),{a,b,v,t}=p
    const h=counts??hits,n=counts?[30,30,30]:schedule.count
    const w=vote(h,n,a,b),y=v===2||w===2?0:v===w?1:-1
    const next=bounded(t+y)
    const {x,n:c}=usesDoubt?belief(p,y):p
    if(geo){
      if(kind==='trit'){
        put(f,4,1,next+1)
        if(v!==w)turn(f,(w-v)*third)
      }else writeInner(f,w,x,c)
      drift=Math.max(drift,angleChange(f,old))
      assert(drift<1e-9&&f.every(s=>s.m===0))
    }else{
      if(kind==='rate'){
        for(let k=0;k<2;k++){
          rate[k]*=7/8
          if(v!==2){
            const j=[a,b][k===0?1-v:v]
            rate[k]+=h[j]/n[j]-1/3
          }
        }
      }
      state={v:w,t:next,x,n:c}
    }
    return w
  }
  // Only controls can read a cue or a complete turn's request histogram.
  return {kind,f,b:geo?f[2]:P.copy(initial[2]),observe,drift:()=>drift,current,
    ...(kind==='cue'?{cue:decide}:{choose:()=>decide()}),
    ...(kind.startsWith('address')?{addresses:finish}:{close:()=>finish()})}
}
