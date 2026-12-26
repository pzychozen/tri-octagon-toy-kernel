
// NGI 10. Node 24.24.0. Read the NGI 09 viewer as data only.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const root=resolve(process.argv[2],'notebook')
const lab=n=>import(pathToFileURL(resolve(root,'TriOcta_Lab/web',n+'.js')).href)
const {portalPhysics:P}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {receiverPair,startRows,rngFor}=await lab('portal-mirror')
const {panelMap,readPanels}=await lab('portal-panel')
const {frame}=await lab('cube-math')
const geo=JSON.parse(readFileSync(resolve(root,'043_Monster_Cube/geometry.json')))
const map=panelMap(frame({vertices:geo.shell,faces:geo.faces}))
const {PI,atan2,sin,cos,acos,min,max,abs,sqrt,sign,floor}=Math
const wrap=t=>atan2(sin(t),cos(t)),clip=x=>min(1,max(-1,x))
const {traces,turns}=JSON.parse(readFileSync(process.argv[3],'utf8').match(/^const data=(.*)$/m)[1])
const blank=()=>({n:0,ask:0,bad:0})
const count=(z,ask,bad)=>{z.n++;z.ask+=+ask;z.bad+=+bad}
const viewer=blank(),early=blank(),surprises=[0,0,0,0],wrong=[0,0,0,0]
let modelGap=0
for(const h of traces)for(const k of ['A','B']){
 let n=0,state=0,prev=false
 for(const [i,[x,a,r,c,y,p,e,z,u,bad,rate]] of h[k].entries()){
   // x and p in the viewer are rounded. Use exact binary outcomes for recursion.
   assert(abs(state-x)<1e-6)
   const b=r*a*(2*y-1),big=state*b<-.2
   assert.equal(+(abs(state)<.32||prev),c)
   assert.equal(+prev,z)
   assert.equal(big,abs(e)>.6)
   assert(abs(p-(1+state*a*r)/2)<1e-6&&abs(y-p-e)<1.1e-6)
   n=big?n+1:0
   if(n){
     assert(n<=4)
     surprises[n-1]++
     if((rate-.5)*state<0)wrong[n-1]++
   }
   state=(7*state+b)/8
   modelGap=max(modelGap,abs(state-u))
   assert(abs(state-u)<1e-6)
   prev=big
   count(viewer,c,bad)
   if(k==='A'&&i>=h.cut&&i<h.cut+16)count(early,c,bad)
 }
}
console.log('viewer',{viewer,early,surprises,wrong,modelGap})
for(const j of [43,44,45,46,47])console.log('A',j+1,traces[1].A[j])
for(const mode of ['plain','equal','half','reference']){
 const b=turns.filter(t=>t.name===mode)
 console.log(mode,b.length,b.filter(t=>t.guess===t.start&&t.spin===t.direction).length)
}
// Only feedback affecting the estimate is the choice-aligned outcome bit.
// All policies use the same public adviser address.
const policies=['one','uncertain','two','mid3','reflect4','fast']
const wants=(m,x,n)=>abs(x)<.32||((m==='one'||m==='fast')&&n>0)||(['two','mid3','reflect4'].includes(m)&&n>=2)
function update(m,x,n,b){
 const j=x*b<-.2?n+1:0
 let u=m==='fast'?(3*x+b)/4:(7*x+b)/8
 if(m==='mid3'&&j===3)u=(x+b)/2
 if(m==='reflect4'&&j===4)u=-sign(x)*clip((1+abs(u))*(8/7)**4-1)
 // After four ordinary surprises the magnitude is <.2, so a check is due
 // anyway and the next outcome cannot extend this run.
 return [clip(u),j%4,j]
}
// New synthetic route bank. A: no reversal, lasting, or exactly four visits.
// Advice is correct with probability .95 or .05 when exactly one road works.
// Predraw all randomness so the policy cannot change the future trial sequence.
function world(seed,N){
 const rand=rngFor(seed)
 return Array.from({length:N},(_,h)=>{
  const cut=42+floor(30*rand())
  const prior=[h%2 ? .95 : .05,h%4<2 ? .05 : .95]
  const samples=Array.from({length:128},()=>[0,1].map(()=>
    [rand()<.5?1:-1,rand(),rand(),rand()]))
  return {cut,prior,samples}
 })
}
function scene(h,t,k,m){
 const [a,u,v,w]=h.samples[t][k]
 const changed=k===0&&t>=h.cut&&(m==='long'||(m==='brief'&&t<h.cut+4))
 const rate=changed?1-h.prior[k]:h.prior[k]
 const right=v<rate?a:-a
 const inspected=u<.2?(w<.5?1:-1):(w<.95?right:-right)
 return {a,inspected,grade:r=>({bad:u>=.2&&r!==right,y:+(u<.1||(u>=.2&&right===r))})}
}
function visit(m,pair,task,quota=null,left=null){
 const [x,n]=pair,preferred=wants(m,x,n),a=task.a
 const ask=quota===null?preferred:quota===left||(quota>0&&preferred)
 const r=ask?task.inspected:(x>=0?1:-1)*a
 const {bad,y}=task.grade(r)
 const b=a*r*(2*y-1)
 const [u,j,z]=update(m,x,n,b)
 return {r,ask,bad,b,u,j,z}
}
const cost=q=>q.bad+.10*q.ask
const bank=world(9132247,512)
for(const regime of ['long','same','brief']){
 const rows={}
 for(const m of policies){
  const all=blank(),a16=blank(),tail=blank(),per=[]
  let reacted=0
  for(const h of bank){
   const s=[[0,0],[0,0]],one=blank()
   for(let t=0;t<128;t++)for(let k=0;k<2;k++){
    const {u,j,z,bad,ask}=visit(m,s[k],scene(h,t,k,regime));s[k]=[u,j]
    reacted+=+(z===4)
    count(all,ask,bad);count(one,ask,bad)
    if(k===0&&t>=h.cut&&t<h.cut+16)count(a16,ask,bad)
    if(k===0&&t>=h.cut+4&&t<h.cut+16)count(tail,ask,bad)
   }
   per.push(cost(one))
  }
  rows[m]=per
  const d=per.map((c,i)=>c-rows.one[i])
  const avg=d.reduce((a,b)=>a+b,0)/d.length
  const se=sqrt(d.reduce((s,x)=>s+(x-avg)**2,0)/(d.length*(d.length-1)))
  console.log(regime,m,JSON.stringify({all,a16,tail,reacted,cost:cost(all),avg,se}))
 }
}
// Exploratory comparison on a separate seed bank. Both programs know
// exactly how many visits remain, with no access to the switch time.
const matched=world(7153113,512)
for(const regime of ['long','brief','same']){
 const ref=[]
 for(const m of ['one','two']){
  const out=blank(),a16=blank(),per=[]
  let forced=0,blocked=0
  for(const h of matched){
   let errors=0
   for(let k=0;k<2;k++){
    let state=[0,0],quota=16
    for(let t=0;t<128;t++){
      const {u,j,bad,ask}=visit(m,state,scene(h,t,k,regime),quota,128-t)
      const preferred=wants(m,...state)
      forced+=+(ask&&!preferred);blocked+=+(preferred&&!ask)
      quota-=+ask
      count(out,ask,bad);errors+=+bad
      if(k===0&&t>=h.cut&&t<h.cut+16)count(a16,ask,bad)
      state=[u,j]
    }
    assert.equal(quota,0)
   }
   if(m==='one')ref.push(errors)
   per.push(errors-ref[per.length])
  }
  const avg=per.reduce((s,x)=>s+x,0)/per.length
  const se=sqrt(per.reduce((s,x)=>s+(x-avg)**2,0)/(per.length*(per.length-1)))
  console.log('equal budget',regime,m,JSON.stringify({out,a16,forced,blocked,avg,se}))
 }
}
// Clock readout and storage. Four base faces plus two opinion faces.
// The seed module is unchanged. Each extra face refers to inner face 1.
const rho=sqrt(3)/2
function code(x,n){
 const v=.5*acos(clip(rho*x))
 return [v,PI-v,PI+v,2*PI-v][n]
}
function decode(t){
 const sector=floor(((t%(2*PI)+2*PI)%(2*PI))/(PI/2))
 return [clip(cos(2*t)/rho),sector]
}
function angle(a,b){
 const obs=readPanels([a,b],map)
 assert(obs.valid)
 const [A,B,C]=obs.powers
 return atan2(sqrt(3)*(B-C),2*A-B-C)
}
const slips=[.1,1,5,14,16].map(deg=>({deg,n:0,quad:0,change:0,maxDiff:0}))
function probe(phi){
 const [x,n]=decode(phi)
 const decide=(y,j)=>wants('two',y,j)?0:sign(y)
 for(const s of slips)for(const dir of [-1,1]){
    const [z,k]=decode(phi+dir*s.deg*PI/180)
    s.n++;s.quad+=+(n!==k)
    s.change+=+(decide(x,n)!==decide(z,k))
    s.maxDiff=max(s.maxDiff,abs(z-x))
 }
}
const initial=startRows(810711,3*32)
const testWorld=world(33513445,32)
let maxX=0,maxBase=0,maxOther=0,streakErrors=0,actionErrors=0,holds=0
const occupied=[0,0,0,0],motion=blank()
for(const [i,h] of testWorld.entries()){
 const faces=[]
 for(let l=0;l<3;l++){
  const {one,two}=receiverPair({pose:'mirror',clock:'ind'},initial[3*i+l])
  faces.push(one,two)
 }
 function wait(n){for(const f of faces){for(let t=0;t<n;t++)free(f,'Z');assert.equal(f.m,0)}}
 wait(128)
 const base=()=>[angle(faces[0],faces[1]),angle(faces[2],faces[3])]
 const ref=base(),bearing=k=>angle(faces[4+k],faces[1]),read=k=>decode(bearing(k))
 const set=(k,x,n)=>P.transform(faces[4+k],'turn',wrap(code(x,n)-bearing(k)))
 const number=[[0,0],[0,0]]
 set(0,0,0);set(1,0,0)
 for(let t=0;t<128;t++)for(let k=0;k<2;k++){
   const env=scene(h,t,k,'long'),old=bearing(1-k)
   probe(bearing(k))
   const a=visit('two',read(k),env),b=visit('two',number[k],env)
   actionErrors+=+(a.ask!==b.ask||a.r!==b.r)
   count(motion,a.ask,a.bad)
   set(k,a.u,a.j)
   number[k]=[b.u,b.j];occupied[a.j]++
   wait(4096);holds++
   maxOther=max(maxOther,abs(wrap(bearing(1-k)-old)))
   base().forEach((x,l)=>maxBase=max(maxBase,abs(wrap(x-ref[l]))))
   for(const l of [0,1]){
     const [x,n]=read(l)
     maxX=max(maxX,abs(x-number[l][0]))
     streakErrors+=+(n!==number[l][1])
   }
 }
}
console.log('slips',JSON.stringify(slips))
console.log('geometry',{holds,occupied,motion,streakErrors,actionErrors,maxX,maxOther,maxBase})
assert(!streakErrors&&!actionErrors&&maxX<1e-8&&maxOther<1e-8&&maxBase<1e-8)
