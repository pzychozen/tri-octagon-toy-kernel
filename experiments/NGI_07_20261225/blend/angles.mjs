// Geometry-only audit. Angles in radians. Editor receives the current reader
// angle, a decoded interval, the current direction gains and the requested index.
// No legacy trajectory or preserved intervention enters the candidate search.
import assert from 'node:assert/strict'
const {PI,atan2,cos,sin,abs,max,min,sqrt,sign}=Math
export const D=PI/180, H=PI/2, wrap=x=>atan2(sin(x),cos(x))
const X=0,Y=-2*PI/3, c=-.5, t=sqrt(.75)
export const axes=[X,Y]
export const margin=(A,m)=>A.h-abs(wrap(m-A.p))
export function common(A,B){
  const s=wrap(B.p-A.p),l=max(-A.h,s-B.h),r=min(A.h,s+B.h)
  return r-l>1e-11?{p:wrap(A.p+(l+r)/2),h:(r-l)/2}:null
}
export const signedArc=([a,b],[u,v])=>{
  const x=a+(u<0?PI:0),y=b+(v<0?PI:0),s=wrap(y-x)
  return {p:wrap(x+s/2),h:(PI-abs(s))/2}
}
export function encode(A,B,f){
  const s=wrap(B.p-A.p),p=common(A,B).p
  return wrap(p+f*wrap(A.p+s*A.h/(A.h+B.h)-p))
}
export function recover(m,w,f,em=0,ew=0){
  const A=signedArc(axes,axes.map(x=>cos(m-x))),h=A.h,y=wrap(m-A.p)
  const k=w-ew
  if(k<=1e-11||abs(y)+em>=h-1e-11)return null
  const b=f*h/(h+k),a=b+(h>=k?1-f:0),d=abs(h-k),g=b+(1-f)/2
  const inv=z=>abs(z)<=a*d?z/a:sign(z)*(d+(abs(z)-a*d)/g)
  const l=inv(y+em)-k,r=inv(y-em)+k
  return r-l>1e-11?{p:wrap(A.p+(l+r)/2),h:(r-l)/2}:null
}
export const gains=(m,directions)=>directions.map(x=>cos(m-x))
// Supplementary branch for first edit, effective target signs under arbitrary
// original-coordinate perturbations in the angular guard.
export function edit(m,B,j,cap,guard){
  if(!B||B.h<=guard)return null
  const [a,b]=gains(m,axes).map((v,i)=>i===j?-v:v)
  const A=signedArc(axes,[a,b])
  if(A.h<=guard)return null
  const z=(cap+1/cap)*.75-.5
  let hi=(z+sqrt(max(0,z*z-4)))/2,lo=1/hi
  // n(r)=(ar,(car−b)/sin(120°)). Its projections along both inward normals
  // of each trimmed cone have to be positive.
  for(const arc of [A,B])for(const d of [-1,1]){
    const phi=arc.p+d*(H-arc.h+guard)
    const P=a*(cos(phi)+c/t*sin(phi)),Q=-b/t*sin(phi)
    if(P>1e-14)lo=max(lo,-Q/P)
    else if(P< -1e-14)hi=min(hi,-Q/P)
    else if(Q<=0)return null
  }
  if(!(hi>lo+1e-12))return null
  const r=lo<1&&hi>1?1:lo>=1?min(2*lo,sqrt(lo*hi)):max(hi/2,sqrt(lo*hi))
  const norm=atan2((c*a*r-b)/t,a*r)
  const u=(r+1/r+.5)/.75,aspect=(u+sqrt(max(0,u*u-4)))/2
  assert(margin(B,norm)>=guard-1e-10&&margin(A,norm)>=guard-1e-10&&aspect<=cap+1e-8)
  return {r,norm,aspect}
}
export function cases(ds,f){
  return ds.map(({b,labels,j,group,code})=>{
    const directions=b.axes.map(([x,y])=>atan2(y,x))
    const A=signedArc(axes,labels),B=signedArc(directions.slice(2),labels.slice(2))
    const M=common(A,B)
    const m=encode(A,B,f),decoded=recover(m,B.h,f)
    assert(abs(wrap(decoded.p-B.p))<1e-10)
    const delta=gains(m,directions).map((v,i)=>abs(v-cos(M.p-directions[i])))
    return {A,B,M,m,j,group,code,directions,delta}
  })
}
export function summarize(ds,f){
  const rows=cases(ds,f)
  const h=rows.filter(({j})=>!j)
  const stat={f,slope:4/f,n:h.length,changed:h.filter(r=>abs(wrap(r.m-r.M.p))>1e-10).length,
    weakestDeg:min(...h.map(r=>margin(r.M,r.m)))/D,
    shiftDeg:max(...h.map(r=>abs(wrap(r.m-r.M.p))))/D,
    meanAbsGain:h.reduce((s,r)=>s+r.delta.reduce((a,b)=>a+b,0),0)/h.length/4,
    maxGain:max(...h.flatMap(r=>r.delta))}
  for(const [key,cap,g] of [['free',Infinity,0],['cap9',9,0],['guard9',9,5*D]]){
    const made=rows.map(({m,j,B})=>edit(m,recover(m,B.h,f),j,cap,g)).filter(Boolean)
    stat[key]=made.length
    stat[key+'Worst']=max(...made.map(z=>z.aspect))
  }
  return stat
}
