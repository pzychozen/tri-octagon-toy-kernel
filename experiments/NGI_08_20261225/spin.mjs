// Can the actual contact change duration at fixed scale? Modulate the
// angular velocity. The contact predicate alone controls the spring.
import {contact} from './natural/local.mjs'
import {observe,input} from '../NGI_05_20261225/continuous/receiver.mjs'
import {free} from '../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {link,springSignal} from '../NGI_07_20261225/gate/spring.mjs'
const {PI,sin,cos,hypot,abs,atan2,asin}=Math,tau=2*PI
const I=[[1,0],[0,1]]
export function wheel(pair,depth=.75,axis=input[0]){
  if(depth<0||depth>=1)throw Error('invalid modulation')
  // Two local components sampled once and discarded at the end of this turn.
  const {r,i}=observe({pair,T:I},axis),norm=hypot(r,i)
  if(norm<1e-10)throw Error('unresolved phase')
  const a=depth*r/norm,b=depth*i/norm
  // Strictly increasing time law. Invert it by interval bisection.
  return t=>{
    const x=tau*(t-Math.floor(t))
    let l=0,h=tau
    for(let j=0;j<43;j++){
      const q=(l+h)/2
      if(q+a*sin(q)+b*(cos(q)-1)<x)l=q
      else h=q
    }
    return 30*(l+h)/(2*PI)
  }
}
// Listener gets only local events on a nominally aligned frame.
export function readPulse(start,end,n,T,depth=.75){
  const base={ticks:T,count:n,k:null,sign:0,error:null}
  if(!depth||!n||end-start!==n||start<=0||end>=T)return base
  const r=PI*(.5-n/T)/depth,i=PI*(1-(start+end)/T)/depth
  const e=PI/(depth*T),mag=hypot(r,i)
  base.radius=mag
  if(e>=1||abs(mag-1)>e+1e-10||abs(i)<=e)return base
  return {...base,k:abs(atan2(i,r))/2,sign:Math.sign(i),error:asin(e)/2}
}
export function spin(inner,outer,{ticks=150,ratio=1,delay=0,depth=.75,blocked=false}={}){
 const at=wheel(inner,depth)
 let first=-1,end=-1,count=0
 for(let n=0;n<ticks;n++){
   const a=inner[0],b=outer[0],{h,v}=b
   const theta=at((n+.5-delay)/(ticks*ratio))
   link(a,b,!blocked&&contact(theta),'spring')
   free(inner[1],'Z');free(outer[1],'Z')
   if(abs(springSignal(h,v,b.v,b.z))>1e-10){
     if(first<0)first=n
     end=n+1;count++
   }
 }
 return readPulse(first,end,count,ticks,depth)
}

// Repeat in the three local panel coordinates. Relabelling the panel
// reference subtracts 0, +120, -120 degrees from the local angle.
const axes=[input[0],[input[1][0],-input[1][1]],input[1]]
const empty={k:null,error:null,sign:0}
export function decodeThree(lengths,depth=.75){
 if(lengths.length!==3||lengths.some(x=>x<=0))return empty
 const [x,y,z]=lengths
 const period=2*(x+y+z)/3
 const r=(y+z)/2-x,i=(z-y)*Math.sqrt(.75)
 const size=1.5*period*depth/PI
 const e=2/(1.5*(period-2)*depth/PI)
 if(e>=1||abs(hypot(r,i)-size)>2+3*depth/PI+1e-9||abs(i)<=2)return {...empty,period}
 return {period,k:abs(atan2(i,r))/2,error:asin(e)/2,sign:Math.sign(i)}
}
export function three(inner,outer,{ratio=1,delay=0,shift=0,depth=.75,blocked=false,drift=0}={}){
 const ticks=480
 // Boundaries are in plant time. Receiver only sees event lengths.
 const periods=[-1,0,1].map(i=>150*ratio*(1+drift*i))
 const lengths=[]
 let index=-1,at,t=delay,on=false
 for(let n=0;n<ticks;n++){
   const u=n+.5
   if(u>=t&&index<3){
     index++
     if(index<3){
       at=wheel(inner,depth,axes[(index+shift)%3])
       t+=periods[index]
     }
   }
   const theta=index<0||index===3?0:at(1+(u-t)/periods[index])
   const a=inner[0],b=outer[0],{h,v}=b
   link(a,b,!blocked&&contact(theta),'spring')
   free(inner[1],'Z');free(outer[1],'Z')
   const high=abs(springSignal(h,v,b.v,b.z))>1e-10
   if(high&&!on)lengths.push(0)
   if(high)lengths[lengths.length-1]++
   on=high
 }
 return {lengths,ticks,...decodeThree(lengths,depth)}
}
