// NGI 08 reference pilot. Arguments: trusted toy checkout, extracted NGI_05_20261225.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const load=p=>import(pathToFileURL(resolve(p)).href)
const base=resolve(process.argv[3],'continuous')
const {startRows,rngFor,make,advance,observe,input:U,scale,rotate,aspect}=await load(resolve(base,'receiver.mjs'))
const lab=n=>load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/'+n+'.js'))
const {portalPhysics:F,target}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {gate,supports}=await lab('inner-gate')
const {frame}=await lab('cube-math')
const geometry=JSON.parse(readFileSync(resolve(process.argv[2],'notebook/043_Monster_Cube/geometry.json')))
const frame3=frame({vertices:geometry.shell,faces:geometry.faces})
const {bank:original}=JSON.parse(readFileSync(resolve(base,'results/design.json')))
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
function contactCheck(){
 let tests=0,margin=1,erasures=0
 const range=S.map((s,i)=>{
  const vals=new Set()
  for(const dir of [1,-1])for(const offset of [0,.23,.5,.77])for(let w=0;w<6;w++){
   const mask=shape(i,offset,dir,60*w)
   vals.add(mask.filter(Boolean).length)
   for(let t=0;t<25;t++){
    const angle=60*w+(t+offset)*60/25*dir
    for(const p of gate(frame3,s,angle).panels){
      tests++;assert.equal(!!p.count,mask[t])
      for(const arc of p.arcs)if(arc.active){
        assert.equal(arc.cuts.length,2)
        for(const c of arc.cuts)margin=min(margin,c.margin)
      }
    }
   }
  }
  for(let j=0;j<1000;j++)vals.add(shape(i,j/1000).filter(Boolean).length)
  assert.deepEqual([...vals].sort((x,y)=>x-y),[low[i],low[i]+1])
  return [s,...[...vals].sort((x,y)=>x-y)]
 })
 for(let j=0;j<625;j++){
  const a=encode(j).map(x=>low[x])
  for(let w=0;w<6;w++)for(let c=0;c<=25;c++){
    const b=a.slice();b[w]=c
    assert.equal(word(b),j);erasures++
  }
 }
 // Two wrong windows can produce a valid but different output.
 const miss=low[0],hit=low[1]
 const collision=word([hit,hit,miss,miss,miss,miss])
 console.log({tests,margin,range,singleWindowTests:erasures,twoErrorsOnZero:collision})
}
contactCheck()
const masks=Array.from({length:4},(_,b)=>S.map((_,d)=>shape(d,[.23,.57,.08,.98][b],b%2?-1:1)))
// Only this plant knows the gate mask, sender and route. A and B are 042 faces.
function plant(A,B,open){
 const prox=open?F.gate(A.h):0
 const f=-.30*(B.h-target)-.1*(B.h-target)*prox
 free(A,'Z')
 F.step(B,0,f,.8,'Z')
}
function residual(h,v,nowV,z){return nowV-.8*v-.05*z+.30*(h-target)}
function transmit(inner,outer,payload,opt={}){
 const [A,A2]=inner.pair,[B,B2]=outer.pair
 const counts=[]
 for(const [index,d] of encode(payload).entries()){
   let count=0
   const schedule=opt.testMasks||masks[opt.run??0]
   for(const bit of schedule[d]){
    const h=B.h,v=B.v,open=bit&&!opt.block
    plant(A,B,open);free(A2,'Z');free(B2,'Z')
    const e=abs(residual(h,v,B.v,B.z))
    if(e>1e-10)count++
    if(opt.log){
      if(open)opt.log.minOn=min(opt.log.minOn,e)
      else opt.log.maxOff=max(opt.log.maxOff,e)
      opt.log.observed+=+(open!==(e>1e-10))
    }
   }
   // Post-measurement corruption. The stream length never changes.
   if(opt.bad)count+=index%2?-1:1
   if(opt.erase===index)count=0
   counts.push(max(0,min(25,count)))
 }
 assert([A,A2,B,B2].every(s=>s.m===0))
 return counts
}
function audit(){
 const rows=startRows(65392,8),log={observed:0,minOn:10,maxOff:0}
 let clean=0,one=0,blocked=0,serial=0
 for(let n=0;n<4;n++){
  const i=make('fixed',rows[n],.2),o=make('fixed',rows[n+4],.9)
  advance(i,4096);advance(o,4096)
  for(let t=0;t<625;t++){
   const j=(t*247+n)%625
   const c=transmit(i,o,j,{run:n,log})
   clean+=+(word(c)===j)
   const a=c.map((v,k)=>v+((k+n)%2?1:-1))
   a[t%6]=0;one+=+(word(a)===j)
   serial+=+(word(transmit(i,o,j,{run:n,bad:true,erase:t%6}))===j)
   blocked+=+(word(transmit(i,o,j,{run:n,block:true}))===null)
  }
 }
 console.log({clean,one,serial,blocked,log})
 assert.equal(clean,2500);assert.equal(serial,2500);assert.equal(blocked,2500)
}
audit()
// Can the five scales be joined continuously during the closed part of a window?
// This static test does not charge the motor or model inertia. Time is in ticks.
function slewTest(){
 const edge=1.5,enter=1.5*60/25
 const gap=max(...supports(.95,enter))
 assert(gap<0)
 let comparisons=0
 for(const a of S)for(const b of S)for(let j=0;j<=300;j++){
  const u=j/300,t=(2*u-1)*edge
  const s=(1-u)*a+u*b
  const panel=gate(frame3,s,t*60/25).panels
  for(const p of panel){assert.equal(p.count,0);comparisons++}
 }
 console.log({comparisons,closedGap:gap,maxScalePerTick:(.95-.86)/3})
}
// Simulate a constant period error with respect to a fixed receiver sampler.
// Six sender windows have duration 25*(1+error) in receiver ticks. The sender
// then stops transmission. The receiver still consumes exactly 150 samples.
function driftTest(){
 for(const error of [-.05,-.02,-.01,0,.01,.02,.05]){
  let correct=0,erased=0,wrong=0
  for(const dir of [-1,1])for(const off of [.23,.57])for(let j=0;j<625;j++){
   const data=encode(j),counts=[0,0,0,0,0,0]
   for(let i=0;i<150;i++){
    const u=(i+off)/(25*(1+error)),k=Math.floor(u)
    if(k>5)continue
    counts[Math.floor(i/25)]+=+(max(...supports(S[data[k]],dir*60*u))>1e-12)
   }
   const v=word(counts)
   if(v===j)correct++
   else if(v===null)erased++
   else wrong++
  }
  console.log({periodError:error,correct,erased,wrong})
 }
}
slewTest()
driftTest()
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
function send(i,o,n){
 const j=payload(i)
 return unpack(transmit(i,o,j,{run:n%4,bad:true,erase:n%6}))
}
function grade(o,axes,labels,queries,guard=false){
 for(const [k,v] of axes.entries()){
   for(const t of guard?[0,5*D,-5*D]:[0])
    if(observe(o,rotate(v,t)).response!==labels[k])return false
 }
 return queries.every(({k,t})=>observe(o,scale(axes[k],t)).response===labels[k]*sign(t))
}
function run(bank,seed){
 const rng=rngFor(seed),starts=startRows(672015,1024)
 const R={seed,n:0,learned:0,ok:0,refused:0,harmed:0,checked:0,oldRepair:0,newRepair:0,
  veto90:0,alias180:0,wrongTag:0,undo:0,undoBlocked:0,evenVeto:0,maxError:0,maxErrorUndo:0}
 for(const line of bank)for(let mask=0;mask<16;mask++){
  const {axes,row,bearing,lessons,queries}=line
  const y=axes.map((_,k)=>mask>>k&1?-1:1)
  if(!meet(arc(U,y),arc(axes.slice(2),y.slice(2))))continue
  for(let j=0;j<2;j++){
   const n=R.n++,o=make('fixed',row,bearing),i=make('fixed',starts[n],rng()*2*PI)
   for(const [step,{k,t}] of lessons.entries()){
    const z=scale(axes[k],t)
    enroll(o,i,z,observe(o,z).response!==y[k]*sign(t),step)
    tick(o,i,1)
    if(step%2===1)tick(o,i,4096)
   }
   R.learned+=+grade(o,axes,y,queries)
   const before=axes.map(v=>observe(o,v).gain)
   const m=rel(o)
   // The planner sees only the decoded width, current outer state and selectors.
   const first=send(i,o,n),T=plan(o,first,j,9,5*D)
   if(T)o.T=T
   tick(o,i,4096)
   if(!T){
    R.refused++
    if(!grade(o,axes,y,queries)||axes.some((v,k)=>abs(before[k]-observe(o,v).gain)>=1e-9))R.harmed++
    continue
   }
   const labels=y.map((v,k)=>k===j?-v:v)
   const e=max(...U.map((u,k)=>abs(observe(o,u).gain-(k===j?-1:1)*before[k])))
   R.maxError=max(e,R.maxError)
   if(e<1e-9&&grade(o,axes,labels,queries,true))R.ok++
   // These three counterfactual tests read angles only, with no state writes.
   if(first.tag&&abs(cos(ang(T[0])))>=1e-8)R.checked++
   R.veto90+=+(estimate(rel(o)+H,T,first.tag)===null)
   const d180=estimate(rel(o)+PI,T,first.tag)
   R.alias180+=+(d180!==null&&abs(d180)<1e-9)
   const fault=((n%2)?1:-1)*(50+29*rng())*D
   F.transform(o.pair[0],'turn',fault)
   const second=send(i,o,n+3)
   const mNow=rel(o),p=ang(o.T[0])
   const classic=wrap(4*mNow-2*p)/4
   R.oldRepair+=+(abs(wrap(mNow-classic-m))<1e-9)
   const wrong=estimate(mNow,o.T,-second.tag)
   R.wrongTag+=+(wrong!==null&&abs(wrap(mNow-wrong-m))>1e-8)
   const delta=estimate(mNow,o.T,second.tag)
   if(delta===null){R.undoBlocked++;continue}
   F.transform(o.pair[0],'turn',-delta)
   R.newRepair+=+(abs(wrap(rel(o)-m))<1e-9)
   const rev=plan(o,second,j,Infinity,0)
   if(!rev){R.undoBlocked++;continue}
   o.T=rev
   tick(o,i,4096)
   const e2=max(...U.map((u,k)=>abs(observe(o,u).gain-before[k])))
   R.maxErrorUndo=max(R.maxErrorUndo,e2)
   if(e2<1e-9&&grade(o,axes,y,queries))R.undo++
   R.evenVeto+=+(estimate(rel(o),o.T,second.tag)===null)
  }
 }
 console.log(R)
}
run(original,80417)
run(fresh(),80418)
