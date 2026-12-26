// Calibration replaces the provisional voting register in this experiment.
// Seven triads, no learner score or inspector counter outside the phases.
import {make,advance,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {move,local,advanceAll,wrap,D} from '../../NGI_08_20261225/reader.mjs'
import {send,ack} from '../../NGI_08_20261225/link/radio.mjs'
import {encode,decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {pack,unpack} from '../../NGI_10_20261225/angle/packet.mjs'
import assert from 'node:assert/strict'
const {PI,abs,cos,sin,asin,sqrt,round}=Math
const band=(angle,center,cap)=>abs(wrap(angle-center*D))<=asin(cap*sqrt(3)/2)/2+1e-12
export const invited=t=>band(t,45,.2)||band(t,225,.6)||band(t,315,.6)
export function frame(x,invite,legacy=false,tol=1e-12){
  const word=pack(x,invite)
  return !legacy&&x < -tol&&(word>>1)===155 ? 622+Number(invite) : word
}
export function receive(word){
  if(word===622||word===623)return {x:0,dir:-1,ask:word===623}
  const v=unpack(word)
  if(!v)throw Error('Invalid spring frame')
  return {...v,dir:v.x>=0?1:-1}
}
export function live(s,h,m,mode){
  const extra=startRows(1256311+h,3).map(z=>make('fixed',z,0).pair[0])
  const refs=[s.inner[1],s.inner[1],s.pair[1]]
  const read=k=>local([extra[k],refs[k]])
  const sense=k=>{
    m.reads++
    const t=read(k)
    return mode.bits?round(t/(2*PI)*2**mode.bits)*2*PI/2**mode.bits:t
  }
  const advanceAux=t=>advance({pair:extra},t)
  const wait=t=>{advanceAll(s,t);advanceAux(t)}
  const turn=(k,t,kind)=>{
    const delta=wrap(t)
    m[kind+'Moves']++;m[kind+'Rad']+=abs(delta)
    move(extra[k],delta)
  }
  const reset=(k,x,n,kind)=>turn(k,encode(x,n)-sense(k),kind)
  function prepare(B){
    reset(0,0,0,'setup')
    reset(1,B.x,B.n,'setup')
    turn(2,PI/6-sense(2),'setup')
  }
  function offer(k,a,probe){
    const t=sense(k),x=decode(t).x,ask=invited(t)
    const word=frame(x,ask,mode.legacy,mode.raw?0:1e-12)
    const f=send(s.inner,s.pair,word)
    advanceAux(f.ticks);m.forward+=f.ticks
    const packet=receive(f.word)
    // The observer sees the decoded packet, advice and an external random probe.
    const d=a*packet.dir,theta=sense(2)
    const enabled=abs(sin(theta))>=.5-1e-12
    const paid=packet.ask&&(enabled||probe<.125)
    function accept(cue){
      assert.equal(cue!==null,paid)
      const route=paid?cue:d
      const duration=10+2*paid
      wait(duration);m.tasks+=duration
      function finish(y){
        const b=a*route*(2*y-1)
        if(paid){
          const H=d*cue,Z=H*(2*y-1)
          turn(2,(H*cos(theta)-Z*sin(theta))/64,'cal')
        }
        const reply=ack(s.pair,s.inner,b>0)
        advanceAux(reply.ticks);m.reverse+=reply.ticks
        if(reply.word==null)throw Error('No spring feedback')
        const b2=reply.word*2-1
        const u=sense(k),p=decode(u)
        const count=p.x*b2<-.2-2e-12?(p.n+1)%4:0
        turn(k,encode((7*p.x+b2)/8,count)-u,'score')
        return {word,received:f.word,b,b2,x,ask,theta,enabled,d,estimate:packet.x}
      }
      return {route,finish}
    }
    return {paid,accept}
  }
  function spin(u,v){
    for(const f of [...s.inner,extra[0],extra[1]])move(f,u)
    for(const f of [...s.pair,extra[2]])move(f,v)
    m.spinMoves+=7;m.spinRad+=4*abs(u)+3*abs(v)
  }
  return {read,advanceAux,wait,prepare,offer,spin,extra,resetA:()=>reset(0,0,0,'reset'),
    perturb:t=>turn(2,t,'fault')}
}
