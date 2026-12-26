// Direct local gain readout, proposed output reflection. No T-bypass,
// inter-clock phase comparison, bearing, saved cue or teacher input.
// T and V are represented by columns.
import {recover,signedArc,axes,D} from './angles.mjs'
const {hypot,atan2,sqrt,cos,sin,abs,max,min}=Math
const det=([x,y],[a,b])=>x*b-y*a
export const dot=([x,y],[a,b])=>x*a+y*b
const scaled=(v,t)=>v.map(x=>x*t),id=v=>scaled(v,1/hypot(...v))
const s=sqrt(.75)
const columns=T=>[id(T[0]),id(T[0].map((x,i)=>-.5*x-s*T[1][i]))]
export const project=(T,C)=>columns(T).map(v=>dot(v,C))
export function localVector(T,[x,y]){
  const [u,v]=columns(T),d=det(u,v)
  if(abs(d)<1e-9)return null
  return id([(x*v[1]-y*u[1])/d,(y*u[0]-x*v[0])/d])
}
export function update(T,measured,j,k,dk,f=.5,dm=0){
  const [u,v]=columns(T)
  const C=localVector(T,measured)
  if(!C)return null
  const m=atan2(C[1],C[0]),B=recover(m,k,f,dm,dk)
  const [a,b]=measured.map((z,i)=>i===j?-z:z)
  const A=signedArc(axes,[a,b]),guard=5*D+9*dm
  if(!B||!a||!b||B.h<=guard)return null
  const d=-dot(u,v),M=(9+1/9)*s*sqrt(1-d*d)-d
  if(M<=2)return null
  let hi=(M+sqrt(M*M-4))/2,lo=1/hi
  for(const domain of [A,B])for(const side of [-1,1]){
    const phi=domain.p+side*(Math.PI/2-domain.h+guard)
    const x=a*(cos(phi)-.5*sin(phi)/s),y=-b*sin(phi)/s
    if(x>1e-13)lo=max(lo,-y/x)
    else if(x< -1e-13)hi=min(hi,-y/x)
    else if(y<=0)return null
  }
  if(hi<=lo+1e-12)return null
  const r=lo<1&&hi>1?1:sqrt(lo*hi)
  const reflect=z=>C.map((x,i)=>2*x*dot(C,z)-z[i])
  const h=(j===0?-1:1)*sqrt(r)
  const X=scaled(reflect(u),h),Y=scaled(reflect(v),-1/h)
  return [X,X.map((x,i)=>(-.5*x-Y[i])/s)]
}
