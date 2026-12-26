// Isolated NGI 07 pilot. Arguments: trusted toy checkout, extracted NGI_05_20261225.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const load=p=>import(pathToFileURL(resolve(p)).href)
const base=resolve(process.argv[3],'continuous')
const {startRows,rngFor,make,advance,observe,input:U,scale,rotate,aspect}=await load(resolve(base,'receiver.mjs'))
const {portalPhysics:F}=await load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/portal-math.js'))
const {bank:original}=JSON.parse(readFileSync(resolve(base,'results/design.json')))
const {PI,cos,sin,atan2,hypot,sqrt,abs,max,min,sign}=Math,H=PI/2,D=PI/180
const I=[[1,0],[0,1]], ang=([x,y])=>atan2(y,x), ray=t=>[cos(t),sin(t)]
const dot=(x,y)=>x[0]*y[0]+x[1]*y[1], wrap=t=>atan2(sin(t),cos(t))
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]]
const unit=x=>scale(x,1/hypot(...x)), apply=(T,x)=>add(scale(T[0],x[0]),scale(T[1],x[1]))
// A separate new design, not the NGI 06 fresh bank.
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
const bank=process.argv.includes('--fresh')?fresh():original
const guardMode=process.argv.includes('--guard')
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

const uncoded={total:0,invertible:0,ambiguous:0,cap9:0,guard9:0,first:0}
const coded={total:0,uncapped:0,cap9:0,guard9:0,worstRead:0,low:90,lowMid:90,changed:0}
const cases=[]
for(const [i,line] of bank.entries())for(let mask=0;mask<16;mask++){
 const y=U.concat(U).map((_,k)=>mask>>k&1?-1:1)
 const A=arc(U,y),B=arc(line.axes.slice(2),y.slice(2)),M=meet(A,B)
 if(!M)continue
 const old=midpointInverse(M.p,B.h),phi=code(A,B),enc=decode(phi,B.h)
 uncoded.total++;coded.total++
 if(!old)uncoded.ambiguous++
 else {uncoded.invertible++;assert(abs(wrap(old.p-B.p))<1e-10)}
 coded.changed+=+(abs(wrap(phi-M.p))>1e-10)
 coded.worstRead=max(coded.worstRead,abs(wrap(enc.p-B.p)))
 coded.low=min(coded.low,(M.h-abs(wrap(phi-M.p)))/D)
 coded.lowMid=min(coded.lowMid,M.h/D)
 for(const j of [0,1]){
  for(const [method,stat,t] of [['original',uncoded,M.p],['new',coded,phi]]){
    const [a,b]=U.map((v,k)=>dot(ray(t),v)*(k===j?-1:1))
    const possible=meet(arc(U,[sign(a),sign(b)]),B)
    const ok=ratio(a,b,B,.5,Infinity,0)!==null
    assert.equal(!!possible,ok)
    if(method==='original')stat.first+=+ok
    else stat.uncapped+=+ok
    stat.cap9+=+(ratio(a,b,B,.5,9,0)!==null)
    stat.guard9+=+(ratio(a,b,B,.5,9,5*D)!==null)
  }
  cases.push({i,line,y,j,mask,A,B})
 }
}
console.log({uncoded,coded})
// Static check. Perturb width information after enrollment. Rebuild the
// effective normal in input coordinates. Ground truth enters only scoring.
function widthTest(type,cap=9,guard=5*D){
 const result={type,accepted:0,trueSigns:0,harmed:0,margin:0}
 const rand=rngFor(891719)
 for(const [n,{A,B,j}] of cases.entries()){
  const m=code(A,B)
  let k=B.h
  if(type==='wrong')k=cases[(n+16)%cases.length].B.h
  if(type==='relative')k+=D*(rand()-.5) // +/- 1 deg full opening
  if(Number.isInteger(type)){
    const step=H/(2**type-1)
    k=Math.round(k/step)*step
  }
  if(k<=0||k>H)continue
  const [a,b]=U.map((v,l)=>dot(ray(m),v)*(l===j?-1:1))
  const z=ratio(a,b,decode(m,k),.5,cap,guard)
  if(z===null)continue
  const norm=atan2((U[1][0]*a*z-b)/(-U[1][1]),a*z)
  const safe=B.h-abs(wrap(norm-B.p))
  result.accepted++
  result.trueSigns+=+(safe>0)
  result.harmed+=+(safe<=0)
  result.margin+=+(safe>=guard-1e-10)
 }
 console.log(JSON.stringify(result))
}
for(const t of ['exact','wrong',4,8,12,'relative'])widthTest(t)

if(process.argv.includes("--angles-only"))process.exit(0)
// This local-only channel bypasses the editable directional map. It measures
// one pair through the same panel powers. No cross-clock carrier product.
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
const gt=(o,axes)=>axes.map(v=>observe(o,v).gain)
const rng=rngFor(734381),initial=startRows(713674,cases.length)
const r={n:0,preCorrect:0,accepted:0,success:0,bad:0,declineStable:0,undo:0,cap9:0,guard9:0,secondPossible:0,
  maxDecodeRad:0,maxGain:0,maxUndo:0,peakAspect:0}
function noiseCheck(o,i,B){
 const z=recover(o,i)
 r.maxDecodeRad=max(r.maxDecodeRad,abs(wrap(z.p-B.p)),abs(z.h-B.h))
}
function grade(o,axes,y,probes){
 return axes.every((v,k)=>observe(o,v).response===y[k])&&probes.every(({k,t})=>
   observe(o,scale(axes[k],t)).response===y[k]*sign(t))
}
const errs=[]
for(const [n,{line,y,j,B}] of cases.entries()){
 const {axes,row,bearing,lessons,queries}=line
 const o=make('fixed',row,bearing),i=make('fixed',initial[n],rng()*2*PI)
 for(const [step,{k,t}] of lessons.entries()){
   const z=scale(axes[k],t)
   const wrong=observe(o,z).response!==sign(t)*y[k]
   enroll(o,i,z,wrong,step)
   tick(o,i,1)
   if(step%2===1)tick(o,i,4096)
 }
 r.n++
 // Audits use the original constraints and never write to the learner.
 r.preCorrect+=+grade(o,axes,y,queries)
 const prev=gt(o,axes)
 slip(i,PI*(2*rng()-1))
 noiseCheck(o,i,B)
 r.cap9+=+!!plan(o,i,j,9,0)
 r.guard9+=+!!plan(o,i,j,9,5*D)
 const ok=guardMode?write(o,i,j,9,5*D):write(o,i,j)
 tick(o,i,4096)
 const out=gt(o,axes)
 const labels=y.map((a,k)=>k===j?-a:a)
 const possible=!!meet(arc(U,labels),B)
 if(ok&&!possible||!guardMode&&possible!==ok)r.bad++
 if(!ok){
   if(grade(o,axes,y,queries)&&out.every((a,k)=>abs(a-prev[k])<1e-9))r.declineStable++
   continue
 }
 r.accepted++;r.peakAspect=max(r.peakAspect,aspect(o.T))
 const e=max(...U.map((_,k)=>abs(out[k]-(k===j?-1:1)*prev[k])))
 r.maxGain=max(r.maxGain,e);errs.push(e)
 if(e<1e-9&&grade(o,axes,labels,queries))r.success++
 if(guardMode){
  for(const turn of [-5*D,5*D])assert(axes.every((u,k)=>observe(o,rotate(u,turn)).response===labels[k]))
 }
 // Independent common turn of both inner faces before the second decision.
 slip(i,PI*(2*rng()-1))
 noiseCheck(o,i,B)
 r.secondPossible+=+!!plan(o,i,1-j,Infinity,0)
 const undo=write(o,i,j)
 tick(o,i,4096)
 const end=gt(o,axes)
 const e2=max(...U.map((_,k)=>abs(end[k]-prev[k])))
 r.maxUndo=max(r.maxUndo,e2)
 if(undo&&e2<1e-9&&grade(o,axes,y,queries))r.undo++
}
r.gainP95=errs.sort((a,b)=>a-b)[Math.floor(errs.length*.95)]

console.log(r)
assert.equal(r.n,1024);assert.equal(r.preCorrect,r.n)
assert.equal(r.bad,0);assert.equal(r.success,r.accepted)
assert.equal(r.declineStable,r.n-r.accepted);assert.equal(r.undo,r.accepted)
assert.equal(r.accepted,guardMode?coded.guard9:512)
assert(r.maxDecodeRad<1e-9)
