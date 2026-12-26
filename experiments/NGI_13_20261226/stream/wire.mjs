// Continuous Research 042 spring, local receiver and demand simulator.
import assert from 'node:assert/strict'
import {portalPhysics as P,target} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {prepared,free,write} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {G} from '../../NGI_12_20261226/common.mjs'
const {sin,cos,PI,sqrt,hypot,abs}=Math,tau=2*PI,rad=PI/180
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const zero=[0,0], T=(t,[u,v])=>(t+u*sin(t)+v*(1-cos(t)))/tau
const O=[3,10,0]
const eligible=(i,t)=>{
 const P=G.sites(t/rad,.885),A=P[i],B=P[19]
 return P.every((x,k)=>k===i||k===19||G.dot(G.sub(A,x),G.sub(B,x))>1e-11)
}
const intervals=O.map((i,j)=>{
 const x=(75+120*j)*rad
 function limit(dir){
   let a=x,b=x+dir*60*rad;assert(eligible(i,a)&&!eligible(i,b))
   for(let t=0;t<50;t++){const m=.5*(a+b);if(eligible(i,m))a=m;else b=m}
   return (a+b)/2
 }
 return [limit(-1),limit(1)]
})
const angle=i=>(intervals[i][0]+intervals[i][1])/2
const label=i=>[.75*cos(angle(i)),.75*sin(angle(i))]
export function schedules(row){
 const teacher=[row.tu,row.tv],copy=[row.u,row.v],longest=label(row.longest)
 const slip=[copy[0]*cos(tau/3)-copy[1]*sin(tau/3),copy[0]*sin(tau/3)+copy[1]*cos(tau/3)]
 const counts=[row.n0,row.n1,row.n2],avoid=label(counts.indexOf(Math.min(...counts))).map(x=>-x)
 return {teacher,copy,longest,uniform:zero,slip,avoid}
}
export function planes(w){
 assert(hypot(...w)<=.750000001)
 const mask=new Int8Array(360).fill(-1)
 intervals.forEach(([a,b],j)=>{
   const l=T(a,w),r=T(b,w)
   for(let n=0;n<360;n++){
     const t=(n+.5)/360
     if(t>l && t<r){assert.equal(mask[n],-1);mask[n]=j}
   }
 })
 return mask
}
export const L=12
function advance(a,b,enabled){
 const h=b.h,force=enabled?-.1*(h-target)*P.gate(a.h):0
 free(a,'Z')
 P.step(b,0,-.30*(h-target)+force,.8,'Z')
}
const start=['A','B'].map(side=>seq(4,k=>prepared(side,0,k,'Z')))
const signs=[-1,1]
// Independent calibration before any evaluation. At settled, zero-memory free
// evolution the drive has period four, so each impulse needs four templates.
const single=seq(4,k=>signs.map(sign=>{
 const a=P.copy(start[0][k])
 P.transform(a,'scale',sign*.01)
 return seq(12,t=>{const v=P.gate(a.h);free(a,'Z');return v})
}))
const endpoints=seq(4,i=>seq(4,j=>signs.map(sign=>{
 const a=P.copy(start[0][i]),b=P.copy(start[1][j])
 const raw=write([a,b],{a:'Z',b:'Z',message:'scale',beta:0,route:'spring'},
   {stop:L,steps:seq(L,t=>({i:t,enabled:true}))},sign).b
 P.transform(a,'scale',sign*.01)
 for(let t=0;t<L;t++)advance(a,b,true)
 assert.deepEqual(raw,b)
 return [b.h,b.v]
})))
for(const side of start)for(const point of side){
 const q=P.copy(point)
 for(let t=0;t<4;t++)free(q,'Z')
 assert(abs(q.h-point.h)<1e-13&&abs(q.v-point.v)<1e-13)
}
function choose(x,coin){return x>0?1:x<0?-1:coin}
// The decoder has no gate mask, teacher, payload or future samples.
// H and V are noisy observations. Z is B's own unperturbed local drive.
export function receive(H,V,Z,t,ac,bc,coin){
 const d=single[ac],a=d[0],b=d[1]
 let h0=H[t],h1=h0,v0=V[t],v1=v0,m=0,s0=0,s1=0
 for(let j=0;j<L;j++){
  const n=t+j,z=.05*Z[n+1],h=H[n]-target
  const residual=V[n+1]-(.8*V[n]+z-.30*h)
  // Nearest of no force and the small-displacement force at unit proximity.
  const on=abs(residual+.1*h)<abs(residual)
  m|=on<<j
  v0=.8*v0+z-(.30+(on?.1*a[j]:0))*(h0-target)
  v1=.8*v1+z-(.30+(on?.1*b[j]:0))*(h1-target)
  h0+=v0;h1+=v1
  s0+=(h0-H[n+1])**2+(v0-V[n+1])**2
  s1+=(h1-H[n+1])**2+(v1-V[n+1])**2
 }
 const [minus,plus]=endpoints[ac][bc]
 const end=(H[t+L]-(plus[0]+minus[0])/2)*(plus[0]-minus[0])+(V[t+L]-(plus[1]+minus[1])/2)*(plus[1]-minus[1])
 return {y:choose(s0-s1,coin),fixed:choose(end,coin),m}
}
// Split independent pseudo-random streams by purpose.
function random(seed){
 let state=seed>>>0
 return ()=>{
   state=state+0x6D2B79F5|0
   let t=Math.imul(state^state>>>15,1|state)
   t=t+Math.imul(t^t>>>7,61|t)^t
   return ((t^t>>>14)>>>0)/4294967296
 }
}
export function tape(row,N){
 const run=key=>random(93114581+170057*row.h+57163789*key)
 const half=u=>u()<.5?-1:1
 const r=run(0),ac=Math.floor(r()*4),bc=Math.floor(r()*4),origin=Math.floor(r()*360)
 const noise=run(1),d=run(2),g=run(3),coin=run(4),missing=run(5)
 const X=new Float64Array(N*24+48),Y=new Float64Array(X.length),drop=new Float64Array(X.length)
 for(let t=0;t<X.length;t++){
   const u=sqrt(-2*Math.log(1-noise())),v=tau*noise()
   X[t]=u*cos(v);Y[t]=u*sin(v);drop[t]=missing()
 }
 const packets=seq(N,()=>{const u=d();return {route:u<row.p0?0:u<row.p0+row.p1?1:2,sign:half(g),guess:half(coin)}})
 return {ac,bc,origin,X,Y,drop,packets}
}
export function stream(input,mask,{spacing=12,late=0,sigma=1e-9,slip=0,loss=0,kind='scale',spring='gated',startTick=null,cap=null}={}){
 const {ac,bc,origin,X,Y,drop,packets}=input,N=packets.length
 const shift=startTick??origin
 const a=P.copy(start[0][ac]),b=P.copy(start[1][bc])
 const length=(N-1)*spacing+L+late
 const H=new Float64Array(length+1),V=new Float64Array(length+1),Z=new Float64Array(length+1)
 const channel=new Uint8Array(length+L), correct=[0,0,0],offered=[0,0,0]
 const requested=new Uint8Array(N)
 let off=0,offRight=0,borrowed=0,borrowedRight=0,budget=0
 let pulses=0,available=0,covered=0,gateErrors=0,full=0,right=0,endpoint=0,nonempty=0
 for(let t=0;t<=length;t++){
   H[t]=b.h+sigma*X[t];V[t]=b.v+sigma*Y[t];Z[t]=b.z
   // Consume exactly 12 samples following the nominal (or delayed) receiver mark.
   const k=(t-L-late)/spacing
   if(k>=0 && Number.isInteger(k)){
    const n=t-L
    const res=receive(H,V,Z,n,(ac+n+slip)%4,(bc+n)%4,packets[k].guess)
    let actual=0
    for(let j=0;j<L;j++)actual|=channel[n+j]<<j
    gateErrors+=+(actual!==res.m)
    const {sign,route}=packets[k]
    if(!requested[k]){off++;offRight+=+(sign===res.y);if(actual!==0){borrowed++;borrowedRight+=+(sign===res.y)}}
    offered[route]++;correct[route]+=+(sign===res.y)
    right+=+(sign===res.y);endpoint+=+(sign===res.fixed);nonempty+=+(res.m!==0)
   }
   if(t===length)break
   if(t%spacing===0 && t/spacing<N){
     const {sign,route}=packets[t/spacing]
     P.transform(a,kind,sign*(kind==='turn'?.025:.01))
     let cnt=0
     for(let j=0;j<L;j++)if(mask[(t+shift+j)%360]===route){if(cap===null)channel[t+j]=1;cnt++}
     requested[t/spacing]=cnt
     if(cap!==null&&cnt===L&&budget<cap){budget++;channel.fill(1,t,t+L)}
     covered+=+(cnt>0);full+=+(cnt===L)
   }
   available+=channel[t]
   channel[t]=+(spring==='all'||(spring==='gated'&&channel[t]&&drop[t]>=loss))
   advance(a,b,channel[t])
   pulses+=channel[t]
 }
 assert.equal(N,offered[0]+offered[1]+offered[2])
 assert(b.m===0&&a.m===0&&Number.isFinite(b.h+a.h+b.v+a.v))
 if(cap!==null)assert.equal(pulses,cap*L)
 return {length,pulses,off,offRight,borrowed,borrowedRight,available,covered,full,right,endpoint,nonempty,gateErrors,
  n0:offered[0],n1:offered[1],n2:offered[2],e0:offered[0]-correct[0],e1:offered[1]-correct[1],e2:offered[2]-correct[2]}
}
