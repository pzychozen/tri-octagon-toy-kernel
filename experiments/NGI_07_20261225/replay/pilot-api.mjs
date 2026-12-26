import assert from 'node:assert/strict'
import {make,advance,observe,input as U,scale,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {PI,cos,sin,atan2,hypot,sqrt,abs,max,min,sign}=Math,H=PI/2,D=PI/180
const I=[[1,0],[0,1]], ang=([x,y])=>atan2(y,x), ray=t=>[cos(t),sin(t)]
const dot=(x,y)=>x[0]*y[0]+x[1]*y[1], wrap=t=>atan2(sin(t),cos(t))
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]]
const unit=x=>scale(x,1/hypot(...x)), apply=(T,x)=>add(scale(T[0],x[0]),scale(T[1],x[1]))

const half=(v,y)=>({p:ang(scale(v,y)),h:H})
function meet(A,B){
 if(!A||!B)return null
 const s=wrap(B.p-A.p)
 const l=max(-A.h,s-B.h),r=min(A.h,s+B.h)
 return r-l>1e-11?{p:wrap(A.p+(l+r)/2),h:(r-l)/2}:null
}
const arc=(axes,y)=>meet(half(axes[0],y[0]),half(axes[1],y[1]))
const primary=p=>arc(U,U.map(u=>sign(dot(u,ray(p)))))
function code(A,B){ // equal fractional slack
 return wrap(A.p+A.h*wrap(B.p-A.p)/(A.h+B.h))
}
function decode(m,k){
 const A=primary(m)
 return {p:wrap(A.p+(A.h+k)/A.h*wrap(m-A.p)),h:k}
}
// Invert the 05/06 midpoint rule when possible.
function midpointInverse(m,k){
 const A=primary(m),y=wrap(m-A.p)
 if(k>A.h+1e-10&&abs(y)<1e-10)return null
 const s=(A.h>=k&&abs(y)<=A.h-k)?y:2*y+sign(y)*(k-A.h)
 return {p:wrap(A.p+s),h:k}
}
const trim=(A,g)=>A.h>g?{p:A.p,h:A.h-g}:null
function ratio(a,b,B,d,cap,guard){
 const M=meet(trim(B,guard),trim(arc(U,[sign(a),sign(b)]),guard))
 if(!M)return null
 const c=U[1][0],s=-U[1][1]
 let lo=0,hi=Infinity
 if(Number.isFinite(cap)){
   const f=(cap+1/cap)*sqrt((1-c*c)*(1-d*d))+2*c*d
   if(f<2-1e-11)return null
   hi=(f+sqrt(max(0,f*f-4)))/2;lo=1/hi
 }
 for(const side of [-1,1]){
   const [x,y]=ray(M.p+side*(H-M.h))
   const u=a*(x+c*y/s),v=-b*y/s
   if(u>0)lo=max(lo,-v/u)
   else if(u<0)hi=min(hi,-v/u)
   else if(v<=0)return null
 }
 if(hi<=lo+1e-12)return null
 // Keep 1 whenever interior. Limit a midpoint when the far bound is
 // effectively absent. A rounded open endpoint must not cause a huge step.
 if(lo<1&&hi>1)return 1
 return lo>=1?min(2*lo,sqrt(hi*lo)):max(hi/2,sqrt(hi*lo))
}


function local(clock){
 const {r,i}=observe({pair:clock.pair,T:I},U[0])
 assert(hypot(r,i)>1e-10)
 return atan2(i,r)
}
const point=(c,t)=>F.transform(c.pair[0],'turn',wrap(t-local(c)))
function tick(o,i,n){advance(o,n);advance(i,n)}
function enroll(o,i,z,wrong,step){
 const d=observe(o,z).response*(wrong?-1:1)
 assert(d)
 const lesson=half(z,d)
 if(step===0){point(o,lesson.p);return}
 if(step===1){point(o,meet({p:local(o),h:H},lesson).p);return}
 const m=local(o)
 const B=step===2?lesson:meet(decode(m,abs(local(i))/2),lesson)
 const A=primary(m)
 assert(B&&meet(A,B))
 point(o,code(A,B))
 point(i,2*B.h) // atan2 may wrap +pi to -pi. abs handles either endpoint.
}
function recover(o,i){
 const m=local(o),k=abs(local(i))/2
 return decode(m,k)
}
function plan(o,i,j,Bmax,G){
 const B=recover(o,i),m=local(o)
 const [a,b]=U.map((u,k)=>observe(o,u).gain*(k===j?-1:1))
 const [x,y]=U.map(u=>unit(apply(o.T,u)))
 const d=-dot(x,y),s=sqrt(1-d*d)
 const r=ratio(a,b,B,d,Bmax,G)
 if(r===null)return null
 // Keep the outer local angle intact. Turn the map's output frame instead.
 const tx=scale(ray(m+atan2((b-a*d)/s,a)),sqrt(r))
 const ty=scale(rotate(tx,-Math.acos(d)),1/r)
 const T=[tx,scale(add(ty,scale(tx,-U[1][0])),1/U[1][1])]
 if(Number.isFinite(Bmax))assert(aspect(T)<Bmax+1e-7)
 return T
}
function write(o,i,j,cap=Infinity,g=0){
 const T=plan(o,i,j,cap,g)
 tick(o,i,1)
 const next=plan(o,i,j,cap,g)
 if(!T||!next)return false
 o.T=next;return true
}
function slip(i,t){for(const face of i.pair)F.transform(face,'turn',t)}

export {plan,enroll,local,tick,recover,write,ratio,decode}
