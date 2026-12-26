// Offline-compatible audit. No cue, edit index, label or previous state enters.
// The public model is standard branch, halfway encoder, calibrated T, q=8 bits.
// cap and guard describe the last accepted policy, not the next request.
import {recover} from '../../NGI_07_20261225/clock.mjs'
const {PI,atan2,sin,cos,hypot,abs,sign,sqrt,min,max,log}=Math
const H=PI/2,D=PI/180,wrap=t=>atan2(sin(t),cos(t)),c=-.5,s=sqrt(.75)
function predict(m,j,p,cap,g,mode){
 const B=recover(m,(j-.5)*H/255,.5)
 if(!B)return null
 // Current image points have bearings p and p−60°. This covers either
 // reversed primary, independently of any prior edit index.
 const a=cos(m-p),b=cos(m-p+PI/3)
 if(min(abs(a),abs(b))<1e-10)return null
 // n=(a*r,(c*a*r-b)/s), with n·X=a*r and n·Y=b.
 const M=[B, ...[0,-2*PI/3].map((t,i)=>{
   const q=t+([a,b][i]<0?PI:0)
   return [q-H,q+H]
 })]
 let lo=0,hi=Infinity
 if(Number.isFinite(cap)){
   const K=(cap+1/cap)*.75-.5
   if(K<2)return null
   hi=(K+sqrt(K*K-4))/2
   lo=1/hi
 }
 for(const [l,h] of M){
   if(h-l<=2*g)return null
   for(const t of [l+g+H,h-g-H]){
    const x=a*(cos(t)+c*sin(t)/s),y=-b*sin(t)/s
    if(abs(x)<1e-14){if(y<=0)return null}
    else if(x>0)lo=max(lo,-y/x)
    else hi=min(hi,-y/x)
   }
 }
 if(hi<=lo+1e-12)return null
 if(mode==='center'&&lo>0&&isFinite(hi)){
   const size=r=>hypot(r*a,(c*r*a-b)/s)
   return (lo*size(hi)+hi*size(lo))/(size(lo)+size(hi))
 }
 if(mode==='geometric'&&lo>0&&isFinite(hi))return sqrt(lo*hi)
 if(lo<1&&hi>1)return 1
 return lo>=1?min(2*lo,sqrt(lo*hi)):max(hi/2,sqrt(lo*hi))
}
export function audit(m,T,message,options={}){
 const {cap=9,guard=5*D,bound=80*D,tolerance=1e-7}=options
 const roots=[]
 const stop=(reason,state='reject')=>({state,delta:null,reason,compatible:roots.length,roots})
 if(!message||!Number.isInteger(message.j)||message.j<=0||message.j>=255||abs(message.tag)!==1)return stop('unresolved')
 if(!Number.isFinite(m)||!(bound>0&&bound<=H))return stop('domain')
 const [[a,b],[x,y]]=T,det=a*y-b*x
 const p=atan2(b,a)
 const q=atan2(c*b-s*y,c*a-s*x)
 const d=cos(p-q)
 if(!Number.isFinite(det+d)||abs(det-1)>tolerance)return stop('determinant')
 if(abs(d+.5)<=tolerance){
   if(abs(sin(p))>tolerance)return stop('even angle')
   if(abs(cos(2*m))<=tolerance||sign(cos(2*m))!==message.tag)return stop('even tag')
   return stop('even parity','even')
 }
 if(abs(d-.5)>tolerance||abs(cos(p))<=tolerance)return stop('odd angle')
 const ratio=hypot(a,b)/hypot(c*a-s*x,c*b-s*y)
 for(let k=0;k<4;k++){
   const z=wrap(p/2+k*H),delta=wrap(m-z)
   if(abs(delta)>bound+1e-9)continue
   const expected=predict(z,message.j,p,cap,guard,options.mode)
   if(expected!==null&&abs(log(expected/ratio))<tolerance)roots.push({bearing:z,delta,tag:sign(cos(2*z)),expected})
 }
 if(roots.length===0)return stop('no consistent root')
 if(roots.length!==1)return stop('multiple roots','ambiguous')
 const {tag,delta}=roots[0]
 if(tag!==message.tag)return stop('tag')
 return {state:abs(delta)>tolerance?'repair':'clear',delta,reason:'unique',compatible:1,roots}
}
export function centerMap(m,j,T,{cap=9,guard=5*D,mode='center'}={}){
 const p=atan2(T[0][1],T[0][0])
 const r=predict(m,j,p,cap,guard,mode)
 if(!(r>0))return null
 const x=[cos(p)*sqrt(r),sin(p)*sqrt(r)]
 const y=[cos(p-PI/3)/sqrt(r),sin(p-PI/3)/sqrt(r)]
 return [x,x.map((v,i)=>(c*v-y[i])/s)]
}
