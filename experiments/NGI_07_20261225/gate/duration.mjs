// A second protocol. The decoder has only ordered binary observations.
// It identifies one complete rising/falling/rising cycle on its own.
import {encode,frameTicks,decode,isOpen} from './pulse.mjs'
export function listen(bits=8,spacing=5){
  const N=frameTicks(bits,spacing)
  let prev=null,first=null,fall=null,t=0
  return open=>{
    const rise=open&&prev===false
    prev=open
    t++
    if(first===null){if(rise)first=t;return null}
    if(!open&&fall===null)fall=t
    if(!rise||!fall)return null
    const period=t-first,count=fall-first,normalized=N*count/period
    return {period,count,normalized,k:decode(spacing*Math.round(normalized/spacing),bits,spacing),samples:t}
  }
}
export function duration(k,bits=8,{spacing=5,offset=13.25,speed=1,direction=1}={}){
  // speed here measures period relative to nominal, not angular velocity.
  const N=frameTicks(bits,spacing)
  const S=encode(k,bits,spacing),detect=listen(bits,spacing)
  const ticks=Math.ceil(2.2*N)+3
  for(let t=0;t<ticks;t++){
    const signal=detect(isOpen(S,offset+direction*60*t/(N*speed)))
    if(signal)return {...signal,ticks}
  }
  return {k:null,ticks}
}
