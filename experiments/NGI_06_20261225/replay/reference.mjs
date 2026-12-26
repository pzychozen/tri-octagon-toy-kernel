// Run with Node 24.24.0. See the work order for the two directory arguments.
// All clocks use continuous/receiver.mjs from Hilmir's NGI 05. No source writes.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
assert(process.argv[2]&&process.argv[3],"Supply the checkout, then NGI_05_20261225")
const base=resolve(process.argv[3],'continuous')
const load=p=>import(pathToFileURL(resolve(p)).href)
const {make,observe,present,advance,rngFor,startRows,scale,rotate,input,degree}=await load(resolve(base,'receiver.mjs'))
const {portalPhysics:P}=await load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/portal-math.js'))
const {bank}=JSON.parse(readFileSync(resolve(base,'results/design.json'),'utf8'))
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
function result(mode){return {mode,n:0,accepted:0,reversed:0,kept:0,both:0,signs:0,rawBoth:0,immediateRaw:0,oldMax:0,editMax:0,rawMax:0,extraTicks:0,maxWait:0,hold:0}}
function score(r,a,b,j,z){
  const k=1-j
  const ex=Math.abs(b[j].gain+a[j].gain),pr=Math.abs(b[k].gain-a[k].gain)
  const raw=Math.max(Math.abs(b[j].r+a[j].r),Math.abs(b[k].r-a[k].r))
  if(z.pre)r.immediateRaw=Math.max(r.immediateRaw,Math.abs(b[j].r+z.pre[j].r),Math.abs(b[k].r-z.pre[k].r))
  r.n++;r.accepted+=+z.ok;r.extraTicks+=z.ticks;r.maxWait=Math.max(r.maxWait,z.ticks)
  r.reversed+=+(ex<tol);r.kept+=+(pr<tol);r.rawBoth+=+(raw<tol)
  r.both+=+(z.ok&&ex<tol&&pr<tol)
  r.signs+=+(b[j].response===-a[j].response&&b[k].response===a[k].response&&!!a[k].response&&!!a[j].response)
  r.oldMax=Math.max(r.oldMax,pr);r.editMax=Math.max(r.editMax,ex);r.rawMax=Math.max(r.rawMax,raw)
}
const probes=(s,U)=>U.map(u=>read(s,u))
const compare=(a,b)=>Math.max(...a.map((x,i)=>Math.abs(x.gain-b[i].gain)))
// Each stream starts with the two gains it really has. The target here is
// one selective reversal per request. Meter holds expected gains for scoring.
function stream(mode,noise=0){
 const n=128,seed=6102947,os=startRows(seed,n),ins=startRows(seed+27,n)
 const r=result(mode+' '+noise+'deg')
 let shapeMiss=0, signStreams=0,perfect=0,worst=0,quiet=0,oldErrors=[],lineFlips=0,unrelated=0,maxDrift=0
 for(let i=0;i<n;i++){
  const rng=rngFor(seed+9703*i),outer=make('fixed',os[i],rng()*2*Math.PI)
  const initial=rng()*2*Math.PI
  const inner=mode==='search'?make('fixed',ins[i],initial):null
  const target=probes(outer,input).map(o=>o.gain)
  let good=true,correct=true
  for(let m=0;m<64;m++){
    const j=+(rng()>.5),error=(2*rng()-1)*noise*degree
    const unseen=rotate(input[0],2*Math.PI*rng())
    const before=probes(outer,input),off=read(outer,unseen)
    const z=proposal(outer,inner,input,j,mode,error)
    if(z.ok&&Math.abs(z.q-(m%2?1:3))>1e-9)shapeMiss++
    const after=probes(outer,input),other=read(outer,unseen)
    score(r,before,after,j,z)
    oldErrors.push(Math.abs(after[1-j].gain-before[1-j].gain))
    lineFlips+=+(off.response!==other.response)
    unrelated+=+(Math.abs(off.gain-other.gain)>=tol)
    target[j]*=-1
    advance(outer,16);if(inner)advance(inner,16)
    const residual=Math.max(...probes(outer,input).map((o,l)=>Math.abs(o.gain-target[l])))
    if(probes(outer,input).some((o,k)=>o.response!==Math.sign(target[k])))correct=false
    if(residual>=tol)good=false
    worst=Math.max(worst,residual)
  }
  const last=probes(outer,input)
  advance(outer,4096);if(inner)advance(inner,4096)
  const end=probes(outer,input)
  maxDrift=Math.max(maxDrift,compare(last,end))
  quiet+=+(compare(last,end)<tol)
  signStreams+=+correct
  perfect+=+(good&&Math.max(...end.map((o,l)=>Math.abs(o.gain-target[l])))<tol)
 }
 oldErrors.sort((a,b)=>a-b)
 console.log(JSON.stringify({...r,shapeMiss,signStreams,perfect,quiet,worst,maxDrift,p95:oldErrors[Math.floor(.95*oldErrors.length)],unrelated,lineFlips}))
 if(!noise&&['analytic','paced','search'].includes(mode)){assert.equal(perfect,n);assert.equal(shapeMiss,0)}
}
// Rebuild the exact first old pair from each uploaded design row. All four
// old masks. Independently request one edit on either line, following the
// first hold. This explicitly retires the old interval on overwrite.
function learned(mode){
 const r=result('05 '+mode),ins=startRows(609492,bank.length)
 for(const [index,b] of bank.entries())for(let mask=0;mask<4;mask++)for(let j=0;j<2;j++){
   const outer=make('arc',b.row,b.bearing)
   const inner=mode==='search'?make('fixed',ins[index],.17+index):null
   if(inner)advance(inner,4098)
   for(const {k,t} of b.lessons.slice(0,2)){
     const z=scale(input[k],t),o=read(outer,z)
     present(outer,z,o,o.response!==Math.sign(t)*((mask>>k)&1?-1:1),false)
     advance(outer,1)
   }
   advance(outer,4096)
   const a=probes(outer,input)
   assert(a.every((o,k)=>o.response===((mask>>k)&1?-1:1)))
   outer.width=null;outer.method='fixed'
   const z=proposal(outer,inner,input,j,mode),post=probes(outer,input)
   score(r,a,post,j,z)
   advance(outer,4096);if(inner)advance(inner,4096)
   const end=probes(outer,input)
   r.hold+=+end.every((o,k)=>Math.abs(o.gain-(k===j?-1:1)*a[k].gain)<tol)
 }
 console.log(JSON.stringify(r))
 if(mode==='search')assert.equal(r.hold,512)
}
for(const m of ['direct','protect','sizeOnly','analytic','paced','search'])stream(m)
stream('search',1)
for(const m of ['direct','protect','search'])learned(m)
// Learn ALL four associations using the provided first-in rule. Rebuild each
// feasible history for each requested correction. No alternate state in a trial.
function feasible(axes,labels){
  const a=axes.map((v,i)=>angle(scale(v,labels[i]))).sort((x,y)=>x-y)
  return Math.max(...a.map((v,i)=>(a[i+1]??a[0]+2*Math.PI)-v))>Math.PI+1e-10
}
function four(){
 const ins=startRows(311751,bank.length)
 const c={n:0,feasible:0,pairExact:0,allSigns:0,allGains:0,feasibleLost:0,reversedOther:0,largest:0}
 for(const [index,b] of bank.entries())for(let code=0;code<16;code++){
   const labels=b.axes.map((_,k)=>((code>>k)&1)?-1:1)
   if(!feasible(b.axes,labels))continue
   for(const j of [0,1]){
     const outer=make('arc',b.row,b.bearing)
     const inner=make('fixed',ins[index],.271+index)
     for(const [i,{k,t}] of b.lessons.entries()){
       const z=scale(b.axes[k],t),o=read(outer,z)
       const a=present(outer,z,o,o.response!==Math.sign(t)*labels[k],false)
       assert(!a.reject)
       advance(outer,1)
       if(i%2===1)advance(outer,4096)
     }
     advance(inner,8196)
     const old=probes(outer,b.axes)
     assert(old.every((o,k)=>o.response===labels[k]))
     outer.method='fixed';outer.width=null
     const z=proposal(outer,inner,input,j,'search')
     assert(z.ok)
     advance(outer,4096);advance(inner,4096)
     const out=probes(outer,b.axes)
     const requested=labels.map((y,k)=>k===j?-y:y)
     const err=out.map((o,k)=>Math.abs(o.gain-(k===j?-1:1)*old[k].gain))
     const fit=feasible(b.axes,requested),ok=out.every((o,k)=>o.response===requested[k])
     if(ok)assert(fit)
     c.n++;c.feasible+=+fit;c.allSigns+=+ok;c.feasibleLost+=+(fit&&!ok)
     c.pairExact+=+(Math.max(...err.slice(0,2))<tol)
     c.allGains+=+(Math.max(...err)<tol)
     c.reversedOther+=+(out[2].response!==old[2].response || out[3].response!==old[3].response)
     c.largest=Math.max(c.largest,...err.slice(2))
   }
 }
 console.log(JSON.stringify({four:c}))
 assert.equal(c.n,1024);assert.equal(c.pairExact,c.n)
}
four()
// Can the *same* two gains coexist with the other two SIGNS? The controller
// can request the old responses to the other two input directions. This is
// privileged replay. No assignment mask or sign-feasibility answer is passed.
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
function replayFour(){
 const ins=startRows(311751,bank.length)
 const c={n:0,feasible:0,approved:0,both:0,restored:0,allGains:0,declinedUnchanged:0,bad:0,maxGainErr:0,weakest:1}
 const ratios=[],aspects=[]
 for(const [index,b] of bank.entries())for(let code=0;code<16;code++){
  const labels=b.axes.map((_,k)=>((code>>k)&1)?-1:1)
  if(!feasible(b.axes,labels))continue
  for(const j of [0,1]){
   const outer=make('arc',b.row,b.bearing)
   const inner=make('fixed',ins[index],.271+index)
   for(const [i,{k,t}] of b.lessons.entries()){
     const z=scale(b.axes[k],t),o=read(outer,z)
     const a=present(outer,z,o,o.response!==Math.sign(t)*labels[k],false)
     assert(!a.reject);advance(outer,1)
     if(i%2===1)advance(outer,4096)
   }
   advance(inner,8196)
   const old=probes(outer,b.axes)
   assert(old.every((o,k)=>o.response===labels[k]))
   outer.method='fixed';outer.width=null
   const z=replayProposal(outer,inner,input,b.axes.slice(2),j)
   advance(outer,4096);advance(inner,4096)
   const out=probes(outer,b.axes),requested=labels.map((y,k)=>k===j?-y:y)
   const fit=feasible(b.axes,requested)
   c.n++;c.feasible+=+fit
   if(!z){c.declinedUnchanged+=+(compare(old,out)<tol);continue}
   c.approved++;ratios.push(z.r);aspects.push(z.aspect)
   const err=out.map((o,k)=>Math.abs(o.gain-(k===j?-1:1)*old[k].gain))
   const pair=Math.max(err[0],err[1])
   const hit=out.every((o,k)=>o.response===requested[k])
   c.both+=+(hit&&pair<tol);c.allGains+=+(Math.max(...err)<tol)
   c.restored+=+(z.r!==1&&hit&&pair<tol)
   c.maxGainErr=Math.max(c.maxGainErr,pair)
   c.weakest=Math.min(c.weakest,...out.map(o=>Math.abs(o.gain)))
   c.bad+=+(!fit||!hit||pair>=tol)
  }
 }
 aspects.sort((a,b)=>a-b)
 console.log(JSON.stringify({replay:{...c,rmin:Math.min(...ratios),rmax:Math.max(...ratios),
   aspectP95:aspects[Math.floor(.95*aspects.length)],aspectMax:Math.max(...aspects),
   atMost3:aspects.filter(a=>a<=3+tol).length,atMost9:aspects.filter(a=>a<=9+tol).length}}))
}
replayFour()
