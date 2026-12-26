// Only local operations. The outer readout never probes an inner face.
// Enrollment and angle inversion use the unchanged NGI 07 half blend.
import {start,lesson,local,observe,advanceAll,U,D,angle,recover,wrap} from '../NGI_07_20261225/clock.mjs'
import {aspect,rotate,scale} from '../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {intersect as join} from '../NGI_06_20261225/memory.mjs'
const {PI,cos,sin,atan2,hypot,sqrt,abs,max,min,sign}=Math,H=PI/2,tau=2*PI,eps=1e-10
const ray=t=>[cos(t),sin(t)],mid=([a,b])=>(a+b)/2,half=([a,b])=>(b-a)/2
const arc=(p,w=H)=>[p-w,p+w]
export const apply=([v,w],[x,y])=>[v[0]*x+w[0]*y,v[1]*x+w[1]*y]
export const move=(face,t)=>P.transform(face,'turn',wrap(t))
export const make=(args,numeric=false)=>start(args,numeric?{six:'numbers'}:{})
export const bearing=s=>{
 const {r,i}=observe(s,U[0])
 return wrap(atan2(i,r)+angle(s.T[0]))
}
export function teach(s,z,bit,h){
 if(s.inner){
   if(!lesson(s,z,bit,h,{mix:.5}))throw Error('inconsistent training')
   if(h===3&&cos(2*local(s.pair))<0)move(s.inner[0],-2*local(s.inner))
 }else{
   // Numeric endpoints use the same initial bearing rule as live clocks.
   const q=observe(s,z).response*(bit?-1:1)
   const C=arc(angle(z)+(q<0?PI:0))
   if(h<2){
     const A=h===0?C:join(arc(local(s.pair)),C)
     move(s.pair[0],mid(A)-local(s.pair))
   }else{
     const A=join(...U.map(u=>arc(angle(u)+(observe(s,u).response<0?PI:0))))
     const B=h===2?C:join([s.l,s.r],C)
     const m=mid(join(A,B)),prop=mid(A)+half(A)*wrap(mid(B)-mid(A))/(half(A)+half(B))
     move(s.pair[0],m+wrap(prop-m)/2-local(s.pair))
     ;[s.l,s.r]=B
   }
   if(h===3)delete s.block
 }
 advanceAll(s,h%2?4097:1)
}
export const pack=(j,tag)=>j===0?512:j===255?513:j*2+(tag<0?1:0)
export function payload(pair){
 const w=local(pair)
 return pack(Math.round(abs(w)*255/PI),sign(w))
}
export function unpack(word){
 if(word===512||word===513)return {j:word===512?0:255,tag:0}
 return Number.isInteger(word)&&word>=2&&word<510?{j:word>>1,tag:word%2?-1:1}:null
}
export function estimate(m,T,tag){
 const p=angle(T[0]),d=cos(p-angle(apply(T,U[1])))
 if(!tag||abs(d-.5)>1e-8||abs(cos(p))<1e-8)return null
 const delta=wrap(2*m-p-(sign(cos(p))===tag?0:PI))/2
 return abs(delta)<=80*D+1e-9?delta:null
}
export function propose(s,j,msg,undo=false){
 const m=bearing(s)
 if(s.inner&&(!msg||!msg.j))return null
 const B=s.inner?recover(m,(msg.k??msg.j*H/255),.5,0,msg.error??H/510):[s.l,s.r]
 return B?plan(s,j,B,m,undo?0:5*D,undo?Infinity:9):null
}
// Reuse the 07 sign and aspect tests. A proposal changes no state.
function plan(s,j,B,m,guard,cap){
  const g=U.map((u,i)=>{
    const o=observe(s,u)
    if(!o.response)return 0
    return (i===j?-1:1)*o.gain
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

export {observe,advanceAll,local,U,D,angle,wrap}
