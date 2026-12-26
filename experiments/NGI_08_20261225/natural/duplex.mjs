// Two existing faces on each side. A conveys contact, B conveys the local
// projection during contact. The second simultaneous spring is a new wiring.
import {contact,shutter} from './local.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
const H=Math.PI/2
export function reader(threshold=1e-10){
  let previous,inside=false,M=0,count=0,first=-1,last=-1,bad=false,samples=0
  let done=null
  return {
    sample(resA,resB){
      if(done)return
      samples++
      const on=Math.abs(resA)>threshold,active=Math.abs(resB)>threshold
      if(active&&!on)bad=true
      if(on&&previous===false)inside=true
      previous=on
      if(!inside)return
      if(on){
        if(active){if(!count)first=M;last=M;count++}
        M++
        return
      }
      const valid=!bad&&count>0&&count<M&&last-first+1===count&&(first===0||last===M-1)
      done={M,count,samples,k:valid?H*count/M:null,sign:valid?(first===0?-1:1):0,error:H/M}
    },
    result(){return done??{M,count,samples,k:null,sign:0,error:H}}
  }
}
export function asyncLive(inner,outer,{ticks=150,period=92,ratio=1,origin=0,
  threshold=1e-10,route='spring',noise=null}={}){
  const I=inner.pair??inner,O=outer.pair??outer,R=reader(threshold)
  for(let n=0;n<ticks;n++){
    const theta=origin+60*n/(period*ratio)
    const open=contact(theta),flag=open&&shutter(I,theta)
    const left=O[0],right=O[1]
    const hA=left.h,hB=right.h,vA=left.v,vB=right.v
    link(I[0],left,open,route)
    link(I[1],right,flag,route)
    R.sample(springSignal(hA,vA,left.v,left.z)+(noise?noise():0),
      springSignal(hB,vB,right.v,right.z)+(noise?noise():0))
  }
  return {...R.result(),ticks}
}
