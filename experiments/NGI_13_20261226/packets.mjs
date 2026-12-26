// Fixed calibration. No eligibility, route, start phase, bit or history input to the classifier.
import {states,write,config,list,TAU,order,rng,rot,world,zero,schedule,C,routeAt} from './common.mjs'
import assert from 'node:assert/strict'
const cache=new Map()
function responses(mask,c){
 const key=16*mask+c
 if(!cache.has(key)){
  const steps=list(12,i=>({i,enabled:!!(mask&(1<<i))}))
  const out=[-1,1].map(sign=>{
   const {b}=write([states[0][c>>2],states[1][c%4]],config,{steps,stop:12},sign)
   assert.equal(b.m,0)
   return [b.h,b.v]
  })
  cache.set(key,out)
 }
 return cache.get(key)
}
const calibration=list(16,c=>{
 const [a,b]=responses(4095,c),x=b[0]-a[0],y=b[1]-a[1],d=Math.hypot(x,y)
 return {h:(a[0]+b[0])/2,v:(a[1]+b[1])/2,x:x/d,y:y/d}
})
function decode(h,v,c){
 const a=calibration[c]
 return +((h-a.h)*a.x+(v-a.v)*a.y>0)
}
export function maskFor([a,b],t){
 let m=0
 for(let i=0;i<12;i++){
   const y=t+i/360,x=y>=1?y-1:y
   if(x>=a&&x<b)m|=1<<i
 }
 return m
}
export function event(u){
 const c=(16*u())|0,s=+(u()<.5),z=Math.sqrt(-2*Math.log(1-u()))*1e-9,a=TAU*u()
 return {c,s,nh:z*Math.cos(a),nv:z*Math.sin(a)}
}
export function score(m,{c,s,nh,nv}){
 const [h,v]=responses(m,c)[s]
 return +(decode(h+nh,v+nv,c)===s)
}
// A training visit is one random start on a circular schedule, with a fresh packet pair.
export function trainPacket({seed,mount,p},kind){
 const u=rng(seed+94211)
 const turns=kind==='long'?240:24
 let w=zero,gx=0,gy=0
 for(let turn=0;turn<turns;turn++){
   const timing=rot(w,mount),plan=schedule(timing),batch=[]
   for(let i=0;i<24;i++){
     const route=order(p,u()),ev=event(u)
     let x
     do{x=u()*TAU}while(1.75*u()>1+w[0]*Math.cos(x)+w[1]*Math.sin(x))
     const start=C.time((x+mount)%TAU,timing),hit=score(maskFor(plan[route],start),ev)
     batch.push([x,hit])
     gx+=(hit-.5)*Math.cos(x);gy+=(hit-.5)*Math.sin(x)
   }
   if(kind==='direct')w=C.update(w,batch)
   else if(kind==='centered')w=C.update(w,batch.map(([x,y])=>[x,y-.45]))
 }
 if(kind==='long'||kind==='short'){
   const r=Math.hypot(gx,gy)
   w=r>1e-12?[.75*gx/r,.75*gy/r]:zero
 }
 return rot(w,mount)
}
export const countCache=()=>cache.size
