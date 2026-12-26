import {link, springSignal} from './gate/spring.mjs'
import {free} from '../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {isOpen} from './gate/pulse.mjs'
// Live learning, sensing and writing. No evaluator import, test label, layout
// number, history or cross-pair phase measurement in the local protocol.
import {make,observe,advance,aspect,rotate,scale,input as U} from '../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import * as six from '../NGI_06_20261225/memory.mjs'
import {encode,countOpen,decode,frameTicks} from './gate/pulse.mjs'
const {PI,abs,sqrt,sin,cos,sign,min,max,hypot,atan2,round}=Math
const H=PI/2,tau=2*PI,I=[[1,0],[0,1]],eps=1e-10
export const D=PI/180,wrap=x=>atan2(sin(x),cos(x)),angle=([x,y])=>atan2(y,x)
const move=(a,t)=>F.transform(a,'turn',wrap(t))
const apply=([v,w],[x,y])=>[v[0]*x+w[0]*y,v[1]*x+w[1]*y]
const ray=t=>[cos(t),sin(t)]
const mid=([l,h])=>(l+h)/2
const half=([l,h])=>(h-l)/2
const arc=(p,w=H)=>[p-w,p+w]
const local=pair=>six.rel(...pair)
const place=(pair,t)=>move(pair[0],t-local(pair))
const join=six.intersect
function sector(m){
  if(U.some(u=>abs(cos(m-angle(u)))<eps))return null
  return join(...U.map(u=>arc(angle(u)+(cos(m-angle(u))<0?PI:0))))
}
export function writeAngle(A,B,f){
  const p=mid(A),a=mid(join(A,B)),b=p+wrap(mid(B)-p)*half(A)/(half(A)+half(B))
  return wrap(a+f*wrap(b-a))
}
// The two linear pieces meet where one interval just contains the other.
// At zero mix the inverse may be set-valued. Fail closed there.
export function recover(m,k,f,em=0,ek=0){
  const A=sector(m)
  if(!A||k<=ek+eps||k>H+eps)return null
  const p=mid(A),h=half(A),y=wrap(m-p),w=k-ek
  if(abs(y)+em>=h-eps)return null
  const b=f*h/(h+w),inside=b+(h>=w?1-f:0),edge=b+(1-f)/2
  function inv(z){
    const a=abs(h-w)
    if(abs(z)<=a*inside+1e-11){
      if(inside>0)return z/inside
      return a>eps?NaN:0
    }
    return sign(z)*(abs(z)-(1-f)*(h-w)/2)/edge
  }
  const lo=p+inv(y+em)-w,hi=p+inv(y-em)+w
  return hi-lo>eps?[lo,hi]:null
}
const grid=(x,d)=>round(x/d)*d
const parity=(m,j)=>(round(m*4096/tau)+j)&1
export function start([row,bearing,inside,offset],cfg){
  if(cfg.six)return six.start(row,bearing,inside,offset,cfg.six)
  return {pair:make('fixed',row,bearing).pair,inner:make('fixed',inside,offset).pair,T:I}
}
export const advanceAll=(s,n)=>six.tick(s,n)
export function lesson(s,z,wrong,index,cfg){
  if(cfg.six){
    const flag=index<2?1:2
    return six.teach(s,z,wrong,flag)==='ok'&&(index!==3||six.finish(s))
  }
  const sense=observe(s,z).response*(wrong?-1:1)
  if(!sense)return false
  const C=arc(angle(z)+(sense<0?PI:0))
  if(index===0){place(s.pair,mid(C));return true}
  const m=local(s.pair)
  if(index===1){
    const A=join(arc(m),C)
    if(!A)return false
    place(s.pair,mid(A))
    return true
  }
  const A=sector(m),f=cfg.mix??1
  // The first later lesson is a semicircle by protocol. Its opening
  // is known from the schedule even when no training link is available.
  const prior=index===3?recover(m,H,f):null
  if(index===3&&!prior)return false
  const B=join(prior,C)
  if(!A||!B||!join(A,B))return false
  const pos=writeAngle(A,B,f),w=2*half(B)
  const invert=cfg.check&&index===3&&parity(pos,round(w*127/PI))
  place(s.pair,pos)
  place(s.inner,invert?-w:w)
  return true
}
// Experimental perturbations applied by the plant, never revealed to a
// local decoder. A known counterturn is a privileged 06 control only.
export function disturb(s,{common,outer,inner,body=0},cfg){
  if(s.inner){
    for(const face of s.inner)move(face,common)
    if(cfg.compensate)for(const face of s.inner)move(face,-common)
    move(s.inner[0],inner)
  }
  for(const face of s.pair)move(face,body)
  move(s.pair[0],outer)
}
// Sending hardware sees only its own pair. The only variable delivered
// over the geometric link is the counted duration. No sender scale or
// angle enters the receiving planner.
function command(pair,c){
  const a=local(pair),k=abs(a)/2,b=c.bits??8,l=c.space??1
  const payload=c.check?(round(k/H*127)+(a<0?128:0))*H/255:k
  return encode(payload,b,l)
}
// On the live channel, only the pre/post local spring residual
// increments the counter. The hidden mask drives the force alone.
function pulse(s,c,ticks){
  const size=command(s.inner,c)
  if(!c.route){
    const heard=countOpen(size,ticks)
    advanceAll(s,ticks)
    return heard
  }
  let count=0
  const a=s.inner[0],b=s.pair[0]
  for(let n=0;n<ticks;n++){
    const {h,v}=b
    link(a,b,isOpen(size,60*(n+.23)/ticks),c.route)
    free(s.inner[1],'Z'); free(s.pair[1],'Z')
    count+=+(Math.abs(springSignal(h,v,b.v,b.z))>1e-10)
  }
  return count
}
function receive(m,count,c){
  const b=c.bits??8,l=c.space??1
  if(c.roundCount)count=l*round(count/l)
  const value=decode(count,b,l)
  if(value===null)return {stop:'frame'}
  if(!c.check)return {k:value,ek:H/(2**b-1)/2}
  const symbol=round(value/H*255),j=symbol&127
  if(parity(m,j)!==(symbol>>7))return {stop:'parity'}
  if(!j||j===127)return {stop:'end'}
  return {k:H*j/127,ek:H/254}
}
function interval(s,c,m,received,external){
  if(c.six&&!c.inverse)return {B:six.recall(s)}
  const w=c.precision,dm=w?tau/(2**w):0,dw=w?H/(2**w-1):0
  let k=received?.k??abs(local(s.inner))/2
  if(c.frozen)k=PI/4
  if(c.foreign)k=external
  if(w)k=grid(k,dw)
  const em=c.bound?(dm/2+(c.em??0)):0
  const ek=c.bound?((received?.ek??dw/2)+(c.ek??0)):0
  const B=recover(m,k,c.mix??1,em,ek)
  return B?{B}:{stop:'ambiguous'}
}
function plan(s,j,B,m,c,guard,cap){
  const g=U.map((u,i)=>{
    const o=observe(s,u)
    if(!o.response)return 0
    const value=c.allQuant?cos(grid(atan2(o.i,o.r),tau/2**c.precision)):o.gain
    return (i===j?-1:1)*value
  })
  if(g.some(x=>abs(x)<eps))return null
  const [a,b]=g
  const ax=U.map(u=>angle(apply(s.T,u)))
  const d=-cos(ax[1]-ax[0]),t=sqrt(1-d*d)
  if(t<eps)return null
  // Independent positive-ratio selection in the X,Y basis.
  const c0=U[1][0],t0=-U[1][1]
  let lo=0,hi=Infinity
  if(isFinite(cap)){
    const K=(cap+1/cap)*t*t0+2*c0*d
    if(K<2-1e-11)return null
    hi=(K+sqrt(max(0,K*K-4)))/2;lo=1/hi
  }
  const primary=join(...U.map((v,i)=>arc(angle(v)+(g[i]<0?PI:0))))
  const A=join(primary,B)
  if(!A||half(A)<=guard+eps)return null
  for(const z of [A[0]+guard+H,A[1]-guard-H]){
    const V=-sin(z)/t0,L=a*(cos(z)-V*c0),R=b*V
    if(abs(L)<1e-14){if(R<=0)return null}
    else if(L>0)lo=max(lo,-R/L)
    else hi=min(hi,-R/L)
  }
  if(!(hi>lo+1e-12))return null
  const r=lo<1&&hi>1?1:lo>=1?min(2*lo,sqrt(lo*hi)):max(hi/2,sqrt(lo*hi))
  const phi=m+atan2((b-d*a)/t,a)
  const x=scale(ray(phi),sqrt(r)),y=scale(rotate(x,-Math.acos(d)),1/r)
  const T=[x,x.map((v,i)=>(c0*v-y[i])/t0)]
  const asp=aspect(T)
  if(!Number.isFinite(asp)||asp>cap+1e-8)return null
  const normal=angle(T.map(([x,y])=>x*cos(m)+y*sin(m)))
  if(abs(wrap(normal-mid(A)))>=half(A)-guard-1e-11)return null
  return {T,r,asp}
}
// A standard odd write leaves an orientation check inside T itself.
// ONLY use the correction under the declared trust and small-slip model.
export function checkMap(s,repair){
  const phi=angle(s.T[0]),d=cos(phi-angle(apply(s.T,U[1])))
  if(abs(d-.5)>1e-8)return null
  const o=observe(s,U[0])
  const m=wrap(atan2(o.i,o.r)+phi)
  const difference=wrap(4*m-2*phi)/4
  if(repair&&abs(difference)>1e-8)move(s.pair[0],-difference)
  return difference
}
export function edit(s,j,c,control={}){
  let count=null,ticks=1
  if(c.gate){
    ticks=frameTicks(c.bits??8,c.space??1)
    count=pulse(s,c,ticks)+(control.tickError??0)
  }else advanceAll(s,ticks)
  let m
  if(c.mapped){
    const o=observe(s,U[0])
    m=wrap(atan2(o.i,o.r)+angle(s.T[0]))
  }else m=local(s.pair)
  if(c.precision)m=grid(m,tau/2**c.precision)
  const packet=c.gate?receive(m,count,c):null
  const base={count,ticks,ok:false}
  if(packet?.stop)return {...base,why:packet.stop}
  const {B,stop}=interval(s,c,m,packet,control.foreign)
  if(stop)return {...base,why:stop}
  let servo=m
  if(c.servo){
    const o=observe(s,U[0])
    servo=wrap(atan2(o.i,o.r)+angle(s.T[0]))
  }
  const p=plan(s,j,B,servo,c,(c.guard??0)*D,c.cap??Infinity)
  if(!p)return {...base,why:'geometry'}
  s.T=p.T
  return {...base,ok:true,r:p.r,asp:p.asp}
}
export {observe,U,local}
