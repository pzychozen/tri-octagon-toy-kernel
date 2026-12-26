// Run with Node 24.24.0. See the work order for the two directory arguments.
// All clocks use continuous/receiver.mjs from Hilmir's NGI 05. No source writes.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
assert(process.argv[2]&&process.argv[3],"Supply the checkout, then NGI_05_20261225")
const base=resolve(process.argv[3],'continuous')
const load=p=>import(pathToFileURL(resolve(p)).href)
const {make,observe,present,advance,rngFor,startRows,scale,rotate,input,degree}=await load(resolve(base,'receiver.mjs'))
const {portalPhysics:P}=await load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/portal-math.js'))
const dot=([a,b],[x,y])=>a*x+b*y
const mag=x=>Math.hypot(...x), unit=x=>scale(x,1/mag(x))
const add=([a,b],[x,y])=>[a+x,b+y]
const det=([a,b],[x,y])=>a*y-b*x
const angle=x=>Math.atan2(x[1],x[0])
const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
const turn=(s,t)=>P.transform(s.pair[0],'turn',wrap(t))
const read=(s,v)=>observe(s,v)
const phase=(s,v)=>{const {r,i}=read(s,v);assert(Math.hypot(r,i)>1e-9);return Math.atan2(i,r)}
function basis(lines,q){
  const p=unit(add(...lines))
  return [[1,0],[0,1]].map(x=>scale(add(x,scale(p,(q-1)*dot(x,p))),1/Math.sqrt(q)))
}
const image=(T,[x,y])=>unit(add(scale(T[0],x),scale(T[1],y)))
// Independent inner trial. Only the two unit cue directions and the measured
// outer relative phases are available. No labels, phase-state copy or reset.
// Each trial makes the inner response to u equal to -conj(outer response)
// after normalization. Seek conjugation on the other cue via the phase error.
function search(inner,lines,u,v,phi,psi,upper=4){
  let lo=1,hi=upper,ticks=0
  const sense=q=>{
    inner.T=basis(lines,q)
    turn(inner,Math.PI-phi-phase(inner,u))
    const error=wrap(phase(inner,v)+psi)*Math.sign(det(u,v))
    advance(inner,1);ticks++
    return error
  }
  let left=sense(lo)
  if(Math.abs(left)<2e-13)return {q:lo,ticks}
  let right=sense(hi)
  if(Math.abs(right)<2e-13)return {q:hi,ticks}
  if(left>0||right<0)return {q:null,ticks}
  for(let i=0;i<48;i++){
    const q=(lo+hi)/2,z=sense(q)
    if(Math.abs(z)<2e-14)return {q,ticks}
    if(z<0)lo=q
    else hi=q
  }
  return {q:(lo+hi)/2,ticks}
}
function proposal(outer,inner,U,j,method,err=0,upper=4){
  const u=U[j],v=U[1-j]
  const phi=phase(outer,u),psi=phase(outer,v)
  let q=1,ticks=0
  if(method==='search'){
    const result=search(inner,U,u,v,phi,psi,upper)
    q=result.q;ticks=result.ticks
    // Receiver is left to evolve freely throughout rehearsal. The evaluator
    // reads its signed gains again after the same number of elapsed ticks.
    advance(outer,ticks)
    if(q===null)return {ok:false,ticks}
  } else if(method==='analytic'||method==='sizeOnly'||method==='paced'){
    const old=dot(image(outer.T,u),image(outer.T,v))
    const raw=dot(u,v)
    q=Math.sqrt((1-old)*(1-raw)/((1+old)*(1+raw)))
  }
  if(method==='paced'){
    ticks=q>2?46:1  // latency measured for this specific search on the panel pair
    advance(outer,ticks)
  }
  const pre=probes(outer,U)
  const T=basis(U,q),oldU=image(outer.T,u),newU=image(T,u)
  let delta=Math.PI-2*phase(outer,u)+angle(newU)-angle(oldU)
  if(method==='protect')delta=-2*phase(outer,v)
  if(method==='sizeOnly')delta=0
  outer.T=T;turn(outer,delta+err)
  return {ok:true,ticks,q,pre}
}
const tol=1e-9
const probes=(s,U)=>U.map(u=>read(s,u))
const apply=(T,[a,b])=>add(scale(T[0],a),scale(T[1],b))
function intervalChoice(outer,U,V,j){
 const [u,v]=U, D=det(u,v)
 const target=probes(outer,U).map((o,k)=>o.gain*(k===j?-1:1))
 let lo=0,hi=Infinity
 for(const w of V){
   const h=read(outer,w).response
   if(!h)return null
   const A=h*target[0]*det(w,v)/D, B=h*target[1]*det(u,w)/D
   if(A>0)lo=Math.max(lo,-B/A)
   else if(A<0)hi=Math.min(hi,-B/A)
   else if(B<=0)return null
 }
 if(!(lo<hi))return null
 if(lo<1&&hi>1)return 1
 if(lo===0)return hi/2
 if(hi===Infinity)return lo*2
 return Math.sqrt(lo*hi)
}
function tilt(U,q,r){
 const [u,v]=U,D=det(u,v),B=basis(U,q)
 return [[1,0],[0,1]].map(w=>apply(B,add(scale(u,Math.sqrt(r)*det(w,v)/D),
    scale(v,det(u,w)/Math.sqrt(r)/D))))
}
function replayProposal(outer,inner,U,V,j){
 const u=U[j],v=U[1-j]
 const phi=phase(outer,u),psi=phase(outer,v)
 const {q,ticks}=search(inner,U,u,v,phi,psi)
 advance(outer,ticks)
 if(q===null)return null
 const r=intervalChoice(outer,U,V,j)
 if(r===null)return null
 const T=tilt(U,q,r)
 inner.T=T
 turn(inner,Math.PI-phase(outer,u)-phase(inner,u))
 // Two privileged directional tests, with live responses and no stored labels.
 if(V.some(w=>read(inner,w).response!==read(outer,w).response))return null
 if(U.some((w,k)=>Math.abs(read(inner,w).gain-(j===k?-1:1)*read(outer,w).gain)>1e-9))return null
 const delta=Math.PI-2*phase(outer,u)+angle(image(T,u))-angle(image(outer.T,u))
 outer.T=T;turn(outer,delta)
 const S=dot(T[0],T[0])+dot(T[1],T[1])
 assert(Math.abs(det(...T)-1)<1e-9)
 return {r,aspect:(S+Math.sqrt(S*S-4))/2}
}
export {proposal,replayProposal}
