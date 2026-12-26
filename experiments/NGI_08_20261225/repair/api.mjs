import assert from 'node:assert/strict'
import {make,startRows,rngFor,advance,observe,input as U,scale,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {PI,cos,sin,atan2,hypot,sqrt,abs,max,min,sign}=Math,H=PI/2,D=PI/180
const I=[[1,0],[0,1]], ang=([x,y])=>atan2(y,x), ray=t=>[cos(t),sin(t)]
const dot=(x,y)=>x[0]*y[0]+x[1]*y[1], wrap=t=>atan2(sin(t),cos(t))
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]]
const unit=x=>scale(x,1/hypot(...x)), apply=(T,x)=>add(scale(T[0],x[0]),scale(T[1],x[1]))
const S=[.86,.89,.91,.93,.95],low=[4,8,12,16,21]
const mod=x=>(x%5+5)%5
// Four base-5 digits with two check symbols. One arbitrary wrong digit correctable.
function encode(j){
 assert(Number.isInteger(j)&&j>=0&&j<625)
 const v=Array.from({length:4},(_,i)=>Math.floor(j/(5**i))%5)
 return [...v,mod(-v.reduce((a,b)=>a+b,0)),mod(-v.reduce((a,b,i)=>a+b*(i+1),0))]
}
function word(counts){
 const a=counts.map(c=>low.findIndex(l=>c>=l-1&&c<=l+2))
 const lost=a.indexOf(-1)
 if(lost>=0){if(a.lastIndexOf(-1)!==lost)return null;a[lost]=0}
 const p=mod(a[0]+a[1]+a[2]+a[3]+a[4]),q=mod(a[0]+2*a[1]+3*a[2]+4*a[3]+a[5])
 if(p||q){
   const idx=!p?5:!q?4:[0,1,2,3].find(i=>mod(p*(i+1))===q)
   if(idx===undefined||(lost>=0&&lost!==idx))return null
   a[idx]=mod(a[idx]-(p||q))
 }
 const j=a[0]+5*a[1]+25*a[2]+125*a[3]
 assert.deepEqual(encode(j),a)
 return j
}
function shape(index,offset=.23,direction=1,shift=0){
 const s=S[index],start=[]
 for(let t=0;t<25;t++){
  const theta=(t+offset)*60/25*direction+shift
  start.push(max(...supports(s,theta))>1e-12)
 }
 return start
}

function fresh(){
 const rng=rngFor(770125)
 return startRows(770126,64).map(row=>{
  const phi=2*PI*rng(),gap=(rng()<.5?1:-1)*(15+150*rng())*D
  const axes=[...U,ray(phi),ray(phi+gap)],x=+(rng()<.5),y=2+(rng()<.5)
  const lessons=[x,1-x,y,5-y].map(k=>({k,t:(rng()<.5?-1:1)*(.25+.4*rng())}))
  const queries=axes.flatMap((v,k)=>[1,-1].map(b=>({k,t:b*(.75+.5*rng())})))
  return {row,axes,lessons,queries,bearing:2*PI*rng()}
 })
}
const half=(v,y)=>({p:ang(scale(v,y)),h:H})
function meet(A,B){
 if(!A||!B)return null
 const s=wrap(B.p-A.p)
 const l=max(-A.h,s-B.h),r=min(A.h,s+B.h)
 return r-l>1e-11?{p:wrap(A.p+(l+r)/2),h:(r-l)/2}:null
}
const arc=(axes,y)=>meet(half(axes[0],y[0]),half(axes[1],y[1]))
const primary=p=>arc(U,U.map(u=>sign(dot(u,ray(p)))))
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

// This local-only channel bypasses the editable directional map. It measures
// one pair through the same panel powers. No cross-clock carrier product.
function local(clock){
 const {r,i}=observe({pair:clock.pair,T:I},U[0])
 assert(hypot(r,i)>1e-10)
 return atan2(i,r)
}
const point=(c,t)=>F.transform(c.pair[0],'turn',wrap(t-local(c)))
function tick(o,i,n){advance(o,n);advance(i,n)}

function rel(o){
 const p=observe(o,U[0]);assert(hypot(p.r,p.i)>1e-10)
 return wrap(atan2(p.i,p.r)+ang(o.T[0]))
}
function offset(h,k,s){
 const y=(max(-h,s-k)+min(h,s+k))/2
 return .5*(y+s*h/(h+k))
}
function decoded(m,k){
 const A=primary(m),y=wrap(m-A.p)
 let lo=-A.h-k,hi=-lo
 for(let t=0;t<56;t++){
  const s=(lo+hi)/2
  if(offset(A.h,k,s)<y)lo=s
  else hi=s
 }
 return {p:wrap(A.p+(lo+hi)/2),h:k}
}
function enroll(o,i,z,wrong,step){
 const d=observe(o,z).response*(wrong?-1:1)
 assert(d)
 const lesson=half(z,d)
 if(step===0){point(o,lesson.p);return}
 if(step===1){point(o,meet({p:local(o),h:H},lesson).p);return}
 const m=local(o),A=primary(m)
 const B=step===2?lesson:meet(decoded(m,H),lesson)
 assert(B&&meet(A,B))
 const bearing=wrap(A.p+offset(A.h,B.h,wrap(B.p-A.p)))
 point(o,bearing)
 // The opening already carries k. Its handedness now carries one check bit.
 point(i,sign(cos(2*bearing))*2*B.h)
}
function payload(i){
 const w=local(i),j=Math.round(abs(w)*255/PI)
 // Keep full width resolution. End bins do not promise a check bit.
 return j===0?512:j===255?513:2*j+(w<0?1:0)
}
function unpack(counts){
 const a=word(counts)
 if(a===null||a>513||a<=1||a===510||a===511)return null
 return a>=512?{j:a===512?0:255,tag:0}:{j:Math.floor(a/2),tag:a%2?-1:1}
}
function plan(o,message,j,Bmax,G){
 if(!message||!message.j)return null
 const m=rel(o)
 const B=decoded(m,(message.j-.5)*H/255)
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
function estimate(mNow,T,tag){
 const [x,y]=U.map(v=>unit(apply(T,v)))
 const p=ang(x)
 if(!tag||abs(dot(x,y)-.5)>1e-8||abs(cos(p))<1e-8)return null
 const p0=wrap(p+(sign(cos(p))===tag?0:PI))
 const delta=.5*wrap(2*mNow-p0)
 // Allow the 80-degree fault range. At larger residuals abstain.
 return abs(delta)<=80*D+1e-9?delta:null
}

export {fresh,plan,enroll,local,tick,decoded,ratio,estimate,rel,unpack,payload,point}
