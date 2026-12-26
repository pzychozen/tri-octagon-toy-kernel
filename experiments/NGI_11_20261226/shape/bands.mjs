// Three registered arcs. Only the two endpoints per arc persist across histories.
// All coordinates used in this file are DEGREES. The observer never sees both roads.
const {PI,abs,min,max,asin,cos,sqrt}=Math
export const deg=PI/180,rho=sqrt(3)/2,price=.10,eta=.15,radius=6,explore=.25
export const centers=[45,135,225,315],counts=[0,2,3]
export const offset=(x,n)=>(n%2?1:-1)*.5*asin(rho*x)/deg
export const inverse=(z,n)=>(n%2?1:-1)*Math.sin(2*z*deg)/rho
export const zero=()=>({x:0,n:0})
export const origin=()=>centers.map(()=>[0,0])
export const orientation=x=>x>=-1e-12?1:-1
export const fixed=(x,n)=>n===0?abs(x)<=.20+1e-12:n>=2&&abs(x)<=.60+1e-12
export function learn(q,a,r,y){
 const b=a*r*(2*y-1)
 q.n=b*q.x<-.2-2e-12?(q.n+1)%4:0
 q.x=(7*q.x+b)/8
}
export const take=([l,r],z)=>r-l>1e-9&&z>=l-1e-10&&z<=r+1e-10
export const nearby=([l,r],z,width=radius)=>min(abs(l-z),abs(r-z))<width-1e-10
const kernel=(d,width)=>max(0,1-abs(d)/width)
const clip=d=>min(30,max(-30,d))
// Conditional on pre-choice context and random audit, the mean score equals
// E[Y_buy - Y_skip] - price. Centering reduces variance when both roads often work.
export function turn(edge,z,pay,y,locked=false,width=radius){
 const delta=eta*(2*(pay?1:-1)*(y-.75)-price)
 const a=clip(edge[0]-delta*kernel(z-edge[0],width))
 const b=clip(edge[1]+delta*kernel(z-edge[1],width))
 const c=locked?0:(a+b)/2,h=max(0,(b-a)/2)
 edge[0]=c-h;edge[1]=c+h
}
// A random number is drawn independently of the arriving street. If selected,
// the first half of [0,explore) buys and the other half withholds the cue.
export function choice(n,edge,z,u,width=radius){
 if(n===1)return {audit:false,buy:false}
 const audit=u<explore&&nearby(edge,z,width)
 return {audit,buy:audit?u<explore/2:take(edge,z)}
}
export function act(a,x,buy,cue){
 if(buy!==(cue!==null))throw Error('cue disclosure')
 return buy?cue:a*orientation(x)
}
