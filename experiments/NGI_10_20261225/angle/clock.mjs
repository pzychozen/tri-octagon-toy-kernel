// Local controller for two opinions on the inner pair. No traffic or labels here.
// The outer clock receives one word. The inner clock receives one returned bit.
import assert from 'node:assert/strict'
import {move,local,advanceAll,wrap,D} from '../../NGI_08_20261225/reader.mjs'
import {send,ack} from '../../NGI_08_20261225/link/radio.mjs'
import {make,advance,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {pack,unpack} from './packet.mjs'
import {learned} from '../decide.mjs'
const {abs,sqrt,PI,cos,acos,min,max,round,floor}=Math
export const rho=sqrt(3)/2
export function encode(x,n){
  const v=acos(rho*x)/2
  return [v,PI-v,PI+v,2*PI-v][n]
}
export function decode(theta){
  const n=floor(((theta%(2*PI)+2*PI)%(2*PI))/(PI/2))
  return {x:min(1,max(-1,cos(2*theta)/rho)),n}
}
export const request=({x,n})=>abs(x)<=.32+1e-12||n>=2
export const action=p=>request(p)?0:p.x>0?1:-1
export function clock(s,h,mode){
  const extra=startRows(411100+h,2).map(r=>make('fixed',r,0).pair[0])
  const angle=k=>local([extra[k],s.inner[1]])
  const read=k=>decode(angle(k))
  const advanceExtra=ticks=>advance({pair:extra},ticks)
  const wait=ticks=>{advanceAll(s,ticks);advanceExtra(ticks)}
  const enrollment=extra.map((face,k)=>{
    const turn=wrap(encode(0,0)-angle(k))
    move(face,turn)
    return abs(turn)
  })
  const step=mode.bits?2*PI/2**mode.bits:0
  const sense=k=>{const t=angle(k);return step?step*round(t/step):t}
  function offer(k){
    const theta=sense(k),before=decode(theta)
    const ask=mode.sectors?mode.sectors(theta):mode.learned?learned(before.x,before.n):request(before)
    const word=pack(before.x,ask)
    const frame=send(s.inner,s.pair,word,{})
    advanceExtra(frame.ticks)
    const packet=unpack(frame.word)
    assert(packet,'unreadable invitation')
    // Only the decoded frame and the public advice reach the outside chooser.
    function choose(advice,inspected){
      const route=packet.ask?inspected:packet.x>=0?advice:-advice
      assert(abs(route)===1)
      const task=10+2*packet.ask
      wait(task)
      function resolve(arrival,jitter=0){
        const bit=advice*route*(2*arrival-1)
        const reply=ack(s.pair,s.inner,bit>0)
        advanceExtra(reply.ticks)
        assert(reply.word!==null,'unreadable feedback')
        const b=2*reply.word-1
        // Read again after the transaction. No score survives in a latch.
        const t=sense(k),{x,n}=decode(t)
        const predictor=mode.quantized?unpack(pack(x,false)).x:x
        const alarm=b*predictor<-.2-2e-12
        const next=(7*x+b)/8,count=alarm?(n+1)%4:0
        const turn=wrap(encode(next,count)-t+jitter*D)
        move(extra[k],turn)
        return {before,bit,b,ask:packet.ask,invited:ask,route,task,word,received:frame.word,
          forecast:packet.x,alarm,next,count,turn,forward:frame.ticks,reverse:reply.ticks}
      }
      return {route,resolve}
    }
    return {inspect:packet.ask,choose}
  }
  return {offer,angle,read,wait,extra,enrollment,advanceExtra}
}
