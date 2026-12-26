// NGI 09. One turn. Contact is the ordinary 043/044 gate.
// Six complete pulse lengths are the only arguments to the observer,
// apart from the public rule. No alignment, spin sense or speed input.
import {axesAt,label as poseLabel} from './orientation.mjs'
import {contact} from '../../NGI_08_20261225/natural/local.mjs'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {observe,input,advance,startRows,make} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {local,move} from '../../NGI_08_20261225/reader.mjs'
const {PI,abs,atan2,sin,cos,hypot,sqrt,max,asin}=Math
export const D=PI/180,turn=2*PI
export const wrap=x=>atan2(sin(x),cos(x))
const mod=(x,n=6)=>(x%n+n)%n
export const rules={
 plain:{power:1,depth:.75,beta:0},       // repeated triple
 equal:{power:2,depth:.75,beta:PI/6},    // doubled harmonic
 half:{power:2,depth:.375,beta:PI/6},    // reduced depth on second half
 reference:{power:0,depth:.375,beta:PI/6}
}
export const orders=Array.from({length:12},(_,i)=>({start:i%6,direction:i<6?1:-1}))
const angles=[0,2*PI/3,-2*PI/3]
const axes=[input[0],[input[1][0],-input[1][1]],input[1]]
const I=[[1,0],[0,1]]
export function prepare(w,seed=98707){
 const [a,b]=startRows(seed,2).map(row=>{const s=make('fixed',row,.7);advance(s,256);return s.pair})
 move(a[0],w-local(a))
 return [a,b]
}
function modulation(pair,k,rule,level){
 // Recover the local unit harmonic from three panel powers. A second
 // triple uses a temporary product. Neither pair is rotated to store it.
 const raw=axis=>observe({pair,T:I},axis)
 const unit=z=>{
   const m=hypot(z.r,z.i)
   return m*level>1e-10?[z.r/m,z.i/m]:null
 }
 const first=unit(raw(axes[k%3]))
 if(!first)return [0,0]  // stop modulating on an unresolved local reading
 if(k<3)return first.map(x=>.75*x)
 const [u,v]=first
 const base=unit(raw(axes[0]))
 if(!base)return [0,0]
 const [p,q]=base
 // Local value exp[i(w-angle)] times exp(i*w) or a known reference.
 const x=rule.power===2?u*p-v*q:rule.power===1?u:cos(angles[k%3])
 const y=rule.power===2?u*q+v*p:rule.power===1?v:-sin(angles[k%3])
 const c=cos(rule.beta)*rule.depth,s=sin(rule.beta)*rule.depth
 return [x*c-y*s,x*s+y*c]
}
function position(k,[a,b],fraction){
 // The q-to-time law is increasing even in the reverse traversal.
 const u=turn*fraction
 let lo=0,hi=turn
 for(let n=0;n<42;n++){
   const q=(lo+hi)/2
   if(q+a*sin(q)+b*(cos(q)-1)<u)lo=q
   else hi=q
 }
 return 60*k+30*(lo+hi)/turn
}
export function live(a,b,rule,{direction=1,start=0,period=150,delay=5,drift=0,slip=0,
    shift=0,level=1,block=false,loss=-1,common=0,noise=0,threshold=1e-10,
    aligned=false,switchTo=null}={}){
 // Six 60 degree sectors, receiver listens from a closed position.
 // aligned = two registered triples with a shared panel relabeling.
 // switchTo emulates an independent rewiring in the second triple.
 const lengths=[]
 let j=-1,k,t=delay,dt,coeff,on=false,seed=8462
 for(let tick=0;tick<960;tick++){
   const x=tick+.5
   if(j<6&&x>=t){
     j++
     if(j<6){
       if(j===3&&slip)move(a[0],slip)
       if(common)for(const f of a)move(f,common)
       const order=j>=3?switchTo:null
       const label=(order?.start??start)+(order?.direction??direction)*j+(j>=3?shift:0)
       k=aligned?mod(label,3)+(j>=3?3:0):mod(label)
       // Sample the one-sided orientation just inside the sector, while
       // contact is closed. Hand only projected-axis rank to the local rule.
       const slot=poseLabel(axesAt(60*k+(direction===1?.0001:59.9999)))
       if(slot===null)throw Error('unresolved sector at entry')
       coeff=modulation(a,slot,rule,level)
       dt=period*(1+drift*(2*j/5-1));t+=dt
     }
   }
   let enabled=false
   if(j>=0&&j<6){
     const f=1+(x-t)/dt
     const theta=position(k,coeff,direction===1?f:1-f)
     enabled=contact(theta)&&j!==loss&&!block
   }
   const {h,v}=b[0]
   link(a[0],b[0],enabled,'spring');free(a[1],'Z');free(b[1],'Z')
   seed=(Math.imul(seed,1664525)+1013904223)>>>0
   const signal=springSignal(h,v,b[0].v,b[0].z)+(seed/2147483648-1)*noise
   const high=abs(signal)>threshold
   if(high&&!on)lengths.push(0)
   if(high)lengths[lengths.length-1]++
   on=high
 }
 if([...a,...b].some(f=>f.m!==0))throw Error('Accumulator changed')
 return lengths
}
export function ideal(w,rule,T=150){
 return Array.from({length:6},(_,k)=>{
   const v=k<3?w:w*rule.power+rule.beta
   return T*(.5-(k<3?.75:rule.depth)*cos(v-angles[k%3])/PI)
 })
}
const principal=([x,y,z])=>atan2(sqrt(3)*(z-y),y+z-2*x)
const strength=([x,y,z])=>hypot((y+z)/2-x,sqrt(.75)*(z-y))
export const bound=asin(2*PI/(1.5*.75*142.5))
export function read(lengths,rule,aligned=false){
 const fail=(reason,n=0)=>({reason,candidates:n,start:null,direction:null,w:null})
 if(lengths.length!==6||lengths.some(y=>!(y>=1)))return fail('pulses')
 const period=lengths.reduce((a,x)=>a+x,0)/3
 if(period<140.5||period>159.5)return fail('period')
 const good=[]
 for(const {start,direction} of orders){
   if(aligned&&start>2)continue
   const v=Array(6)
   lengths.forEach((t,j)=>{
     const k=start+direction*j
     v[aligned?mod(k,3)+(j>=3?3:0):mod(k)]=t
   })
   if(strength(v)<45)continue
   const w=principal(v),expected=ideal(w,rule,period)
   const residual=max(...v.map((x,j)=>abs(x-expected[j])))
   // Bound for half and reference. The equal-depth comparison has twice
   // the second harmonic slope. Increase its allowance accordingly.
   const cutoff=rule.power===2&&rule.depth===.75?5.5:4
   if(residual<=cutoff)good.push({start,direction,w,residual,period})
 }
 return good.length===1?{...good[0],reason:'unique',candidates:1}:fail(good.length?'ambiguous':'no fit',good.length)
}
