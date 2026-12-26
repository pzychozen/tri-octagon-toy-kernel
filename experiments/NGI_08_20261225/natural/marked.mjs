// Reference spring A drops out only during the first half of the double
// contact. Existing onset of the second arc and exchange of dominant arc
// delimit that gap. Receiver needs the two residual streams, no direction.
import {model,fixedScale,shutter} from './local.mjs'
import {intervals,supports,mod,gate} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
const H=Math.PI/2
const entry=intervals(fixedScale).segments.find(x=>x.count===2).from
export const fraction=(entry-15)/30
// Reference expressed directly in terms of the finite octagon's active arcs.
const leftID=[2,10,17,1,12,20]
export function literal(theta){
  const p=gate(model,fixedScale,theta).panels[0]
  if(!p.count)return false
  if(p.count===1)return true
  const left=leftID[Math.floor(mod(theta)/60)]
  const [right]=p.active.filter(id=>id!==left)
  return p.arcs[right].gap>=p.arcs[left].gap-1e-12
}
// Equivalent support test for live execution.
export function mark(theta){
  const b=supports(fixedScale,theta),both=b[0]>1e-12
  return b[1]>1e-12 && (!both||mod(theta,60)>=30-1e-10)
}
function segment(high){
  return {high,n:0,first:-1,last:-1,count:0}
}
export function markedReader(threshold=1e-10,speedRatio=1){
  if(speedRatio<1)throw Error('Upper/lower speed ratio must be >=1')
  let samples=0,segments=[],done=null,previous
  return {
    sample(a,b){
      if(done)return
      samples++
      const high=Math.abs(a)>threshold,seen=Math.abs(b)>threshold
      if(previous!==undefined&&high!==previous){
        if(!high&&segments.length===3){
          const [u,v,w]=segments,m=u.n+v.n+w.n,direction=u.n<w.n?1:-1
          const counts=direction>0?[u.n,v.n,w.n]:[w.n,v.n,u.n]
          const ratios=[fraction,.5-fraction,.5]
          if(m>=20&&counts.every((n,i)=>Math.abs(n-m*ratios[i])<=1+ratios[i]+1e-10)){
            const count=u.count+v.count+w.count
            let first=-1,last=-1,base=0
            for(const g of segments){
              if(g.count&&first<0)first=base+g.first
              if(g.count)last=base+g.last
              base+=g.n
            }
            const valid=count>0&&count<m&&last-first+1===count&&(first===0||last===m-1)
            const lo=(count-1)/m,hi=(count+1)/m
            const lower=H*lo/(lo+(1-lo)*speedRatio)
            const upper=H*hi*speedRatio/(hi*speedRatio+1-hi)
            done={M:m,count,samples,direction,sign:valid?(first===0?-1:1)*direction:0,
              k:valid?H*count/m:null,error:valid?Math.max(H*count/m-lower,upper-H*count/m):H}
            return
          }
          segments.shift();segments.shift()
        }
        if(high||segments.length)segments.push(segment(high))
      }
      previous=high
      const g=segments.at(-1)
      if(!g)return
      if(seen){if(!g.count)g.first=g.n;g.last=g.n;g.count++}
      g.n++
    },
    result(){return done??{M:0,count:0,samples,k:null,sign:0,error:H}}
  }
}
// Local experiment. Drift is a sinusoidal fractional speed modulation.
// The decoder has no access to the instantaneous motion, step or shock.
export function markedLive(inner,outer,{ticks=150,period=92,ratio=1,origin=0,
  threshold=1e-10,route='spring',noise=null,drift=0,speedRatio=1}={}){
  const I=inner.pair??inner,O=outer.pair??outer,R=markedReader(threshold,speedRatio)
  let theta=origin
  for(let n=0;n<ticks;n++){
    const left=O[0],right=O[1],a=mark(theta),b=shutter(I,theta)
    const hA=left.h,hB=right.h,vA=left.v,vB=right.v
    link(I[0],left,a,route);link(I[1],right,b,route)
    R.sample(springSignal(hA,vA,left.v,left.z)+(noise?noise():0),
      springSignal(hB,vB,right.v,right.z)+(noise?noise():0))
    theta+=60*(1+drift*Math.sin(2*Math.PI*n/period))/(period*ratio)
  }
  return {...R.result(),ticks}
}
