// Direct angular simulation of the new seven-coordinate assignment.
// Four protected bases are assumed fixed. No free-evolution or spring claim.
// The paired scalar recurrence supplies the control. Neither controller sees
// route outcomes for the alternative road, actual quality or switch times.
import assert from 'node:assert/strict'
const {abs,PI,sin,cos,acos,asin,atan2,min,max}=Math, rho=Math.sqrt(3)/2
const T=2*PI,base=PI/6
export const degrees=t=>t*180/PI
const polar=(x,n)=>{
  const v=acos(rho*x)/2
  return [v,PI-v,PI+v,T-v][n]
}
const zero=x=>abs(x)<=1e-12?0:x
const score=z=>zero(min(1,max(-1,cos(2*z)/rho)))
const count=z=>Math.floor(2*z/PI)
const direction=x=>x>=0?1:-1
const shift=(theta,H,Z)=>theta+(H*cos(theta)-Z*sin(theta))/64
const project=t=>atan2(sin(t),cos(t))
const buy=(theta,u)=>abs(sin(theta))>=.5-1e-12||u<.125
const near=(x,y)=>abs(x-y)<5e-10
const angularInvitation=z=>abs(z-PI/4)<=asin(.20*rho)/2+1e-12||
      abs(z-5*PI/4)<=asin(.60*rho)/2+1e-12||abs(z-7*PI/4)<=asin(.60*rho)/2+1e-12
const numericInvitation=(x,n)=>n>=2||(n===0&&abs(x)<=.20+1e-12)
export function start(){return {phi:[PI/4,PI/4],theta:base,x:[0,0],n:[0,0],tau:base}}
export function copy(s){return {phi:s.phi.slice(),theta:s.theta,x:s.x.slice(),n:s.n.slice(),tau:s.tau}}
export function invited(s,k){
  const ask=angularInvitation(s.phi[k])
  assert.equal(ask,numericInvitation(s.x[k],s.n[k]))
  return ask
}
export function before(s,k,a,u,paidExposure){
  const D=direction(score(s.phi[k]))*a
  const pay=paidExposure||invited(s,k)&&buy(s.theta,u)
  assert.equal(D,direction(s.x[k])*a)
  assert.equal(pay,paidExposure||numericInvitation(s.x[k],s.n[k])&&buy(s.tau,u))
  return {D,pay}
}
export const choose=(D,pay,C)=>{
 if(pay!==(C!==null))throw Error('inspection access')
 return pay?C:D
}
export function learn(s,k,a,D,pay,R,Y){
  const x=score(s.phi[k]),n=count(s.phi[k]),b=a*R*(2*Y-1)
  s.phi[k]=polar((7*x+b)/8,x*b<-.20-2e-12?(n+1)%4:0)
  s.n[k]=s.x[k]*b<-.20-2e-12?(s.n[k]+1)%4:0
  s.x[k]=zero((7*s.x[k]+b)/8)
  let H=0,Z=0
  if(pay){
    H=D*R;Z=H*(2*Y-1)
    s.theta=project(shift(s.theta,H,Z))
    s.tau+=D*R*(cos(s.tau)-(2*Y-1)*sin(s.tau))/64
  }
  if(!near(score(s.phi[k]),s.x[k])||count(s.phi[k])!==s.n[k]||
     !near(project(s.theta-s.tau),0))throw Error('matched controller divergence')
  return {H,Z}
}
export const register=s=>[s.phi[1],s.x[1],s.n[1]]
// The matched participant sees two possible reliability readings in the
// labelled comparison, and only the latest one when pooling indiscriminately.
export function decide(s,previous,a,u,sameInspector){
 const D=direction(score(s.phi[1]))*a
 const open=invited(s,1)
 assert(open)
 const shared=buy(s.theta,u), own=buy(previous.theta,u)
 const routed=sameInspector?shared:own
 assert.equal(D,direction(s.x[1])*a)
 assert.equal(shared,buy(s.tau,u));assert.equal(own,buy(previous.tau,u))
 return {D,pay:{pooled:shared,routed,held:own,fixed:open,skip:false},
   priority:{pooled:abs(sin(s.theta)),routed:abs(sin((sameInspector?s:previous).theta)),held:abs(sin(previous.theta)),fixed:1}}
}
