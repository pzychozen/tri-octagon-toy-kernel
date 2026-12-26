// Local reads only. Relative signed panel angles and 042 spring observations.
import {local,move,wrap,D,advanceAll} from '../../NGI_08_20261225/reader.mjs'
import {send,ack} from '../../NGI_08_20261225/link/radio.mjs'
import {make,advance,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {pack,unpack} from '../../NGI_10_20261225/angle/packet.mjs'
const {PI,min,max,sign,abs,round,cos,acos,floor,sqrt} = Math
const rho=sqrt(3)/2,H=PI/2,T=2*PI,clip=x=>min(1,max(-1,x))
const mod=(x,n)=>(x%n+n)%n
export function encodeInner({x,n=0,j=0}){
  if(j) return wrap((j-1)*H + sign(x)*(3+36*(abs(x)-.75))*D)
  const u=acos(clip(x)*rho)/2
  return wrap([u,PI-u,PI+u,-u][n])
}
export function readInner(t) {
  const r=round(t/H), v=t-r*H
  if(abs(v)<13.5*D) return {x:sign(v)*clip(.75+(abs(v)/D-3)/36),n:0,j:1+mod(r,4)}
  return {x:clip(cos(2*t)/rho),n:mod(floor(t/H),4),j:0}
}
// Each outer slot has idle or sign × {1 ; 1,2 ; 1,2,3} votes after 1,2,3 visits.
export const encodeOuter=([a,b])=>wrap(T*(a+13*b)/169)
export const readOuter=t=>{const c=mod(round(169*t/T),169);return [c%13,floor(c/13)]}
const slot=(s,r,m)=> (s<0?6:0) + r*(r-1)/2+m
const fields=x=>{const h=(x-1)%6+1,r=h>3?3:h>1?2:1;return {s:x>6?-1:1,r,m:h-r*(r-1)/2}}
function offer({x,j,n}){
  if (j) return j===1?(x>0?622:623):624
  return pack(x,abs(x)<=.32+1e-12||n>=2)
}
function updateInner({x,n,j},bit) {
  const b=bit?1:-1
  if(j===4) return {x:bit?-x:x} // last return slot is a decision
  if(j) return j===1&&b*x>0?{x}:{x,j:j+1}
  const c=x*b<-.2-2e-12?n+1:0,u=(7*x+b)/8
  if(c===4)return {x:sign(u)*min(1,(1+abs(u))*(8/7)**4-1),j:1}
  return {x:u,n:c}
}
function listen(w,z,a) {
  if(w===624) {
    if(!z) throw Error('missing provisional vote')
    const {s,r,m}=fields(z)
    return {ask:false,route:()=>a*s,vote:b=>{
      const updated=m+Number(b===s)
      return r===3 ? [0,updated>=3] : [slot(s,r+1,updated),b>0]
    }}
  }
  if(z) throw Error('unexpected provisional vote')
  if(w===622||w===623){
    const s=w===622?-1:1
    return {ask:true,route:v=>v,vote:b=>[b===s?slot(s,1,1):0,b>0]}
  }
  const p=unpack(w)
  if(!p) throw Error('missing frame')
  return {ask:p.ask,route:v=>p.ask?v:p.x<0?-a:a,vote:b=>[0,b>0]}
}
export function machine(s,h,cost,damage=0,repeats=1){
  const extra=startRows(8546713+h,3).map(row=>make('fixed',row,0).pair[0])
  const inner=k=>local([extra[k],s.inner[1]])
  const outer=()=>local([extra[2],s.pair[1]])
  const tick=t=>advance({pair:extra},t),wait=t=>{advanceAll(s,t);tick(t)}
  const turn=(k,dt,kind)=>{
    cost[kind+'Moves']++;cost[kind+'Rad']+=abs(wrap(dt))
    move(extra[k],dt)
  }
  for(let k=0;k<3;k++)turn(k,k<2?encodeInner({x:0})-inner(k):-outer(),'setup')
  function start(k,a){
    const w=offer(readInner(inner(k)))
    const f=send(s.inner,s.pair,w)
    tick(f.ticks);cost.wireTicks+=f.ticks
    if(f.word==null)throw Error('forward link')
    cost.frameFaults+=+(f.word!==w)
    const z=readOuter(outer())
    const {ask,route,vote}=listen(f.word,z[k],a)
    function act(v){
      const r=route(v)
      const t=10+2*ask;wait(t);cost.taskTicks+=t
      function observe(y) {
        const b=a*r*(2*y-1)
        const [fresh,bit]=vote(b)
        const terminal=z[k]!==0&&fields(z[k]).r===3
        if(fresh!==z[k]){
          z[k]=fresh
          turn(2,encodeOuter(z)-outer(),'outer')
        }
        // A deliberately false final count in the separate fault arm.
        const copies=terminal?repeats:1
        const replies=[]
        for(let i=0;i<copies;i++){
          const flip=terminal&&i<damage
          const ret=ack(s.pair,s.inner,bit,flip?{replace:[bit?4:21]}:{})
          tick(ret.ticks);cost.wireTicks+=ret.ticks
          if(ret.word==null)throw Error('return link')
          cost.frameFaults+=+(+bit!==ret.word)
          replies.push(ret.word)
        }
        const heard=+(replies.reduce((a,x)=>a+x,0)>copies/2)
        cost.extraTicks+=25*(copies-1);cost.replyFaults+=+(+bit!==heard)
        const now=inner(k)
        turn(k,encodeInner(updateInner(readInner(now),heard))-now,'inner')
        return {w,b,terminal,bit:+bit,heard,replies:replies.join('|')}
      }
      return {r,observe}
    }
    return {ask,act}
  }
  function spin(a,b){
    for(const f of [...s.pair,extra[2]])move(f,a)
    for(const f of [...s.inner,extra[0],extra[1]])move(f,b)
    cost.disturbMoves+=7;cost.disturbRad+=abs(a)*3+abs(b)*4
  }
  return {extra,wait,tick,start,spin,read:k=>readInner(inner(k)),outer,slots:()=>readOuter(outer())}
}
