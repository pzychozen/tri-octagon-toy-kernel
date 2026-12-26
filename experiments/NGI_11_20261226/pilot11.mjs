// NGI 11. Node 24.24.0. Read the NGI 10 viewer as data only.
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
const {PI,atan2,sin,cos,abs,sqrt,floor,max}=Math
const rad=PI/180
// Set this to 0 to reproduce the initial roundoff failure.
const zeroTolerance=1e-12
const wrap=t=>atan2(sin(t),cos(t))
const source=readFileSync(process.argv[3],'utf8')
const {live,tests,gain}=JSON.parse(source.match(/^const data=(\{.*\}), \$=id/m)[1])
for(const r of live){
 assert.equal(r.b,r.advice*r.route*(2*r.y-1))
 assert.equal(r.numCheck,r.check);assert.equal(r.numRoute,r.route)
 assert(abs(r.x1-r.numX)<1e-12)
 if(r.world!=='outage'&&r.t>=27&&r.t<=30)
   console.log(r.world,r.t,r.word,r.y,r.tie,r.b,r.x1)
}
for(const p of ['two','learned','combined']){
 const rows=tests.filter(r=>r.condition==='challenge_0.95_free_0.1_'+p)
 assert.equal(rows.length,4)
 console.log('viewer',p,...['paid','errors','penalty'].map(k=>rows.reduce((a,r)=>a+r[k],0)))
}
console.log('rows',live.length,tests.length)
assert.deepEqual(gain.high.map((x,i)=>x>.1?i:-1).filter(i=>i>=0),[0,10,11,12])
assert(!gain.low.some(x=>x>.1))
// Exact counts, units of 1/800. Default road is positive, inspector 9/10.
// Rows give counts per 40 for only default, only opposite, both, neither.
function law([p,n,w,f]){
 return [p*18+w*10,n*2+f*10,n*18+w*10,p*2+f*10]
}
const world1=[9,1,21,9],world2=[19,11,3,7]
assert.deepEqual(law(world1),law(world2))
console.log('identical observed counts',law(world1),'skip success',world1[0]+world1[2],world2[0]+world2[2])
// New experiment. The inspector has a persistent angle across histories.
// Each history resets both adviser scores. Policies share all draws.
const base=PI/6,eta=1/64,L=128,streams=24
const tau=(theta,h,y)=>theta+eta*h*(cos(theta)-(2*y-1)*sin(theta))
const above=(theta,beta)=>abs(sin(theta))>=sin(beta)-1e-12
const methods=['skip','fixed','two','angle','mid','noProbe','yOnly','privileged']
function draw(rand,acc,skew=false){
 const n=112+floor(48*rand()),cut=56+floor(24*rand())
 const fork=floor(4*rand()),old=[rand()<.5?1:-1,rand()<.5?1:-1]
 const tasks=[]
 for(let t=0;t<n;t++){
   const first=+(rand()<.5)
   for(const k of [first,1-first]){
     const changed=k===0&&fork!==3&&t>=cut
     const first4=changed&&t<cut+4,closed=changed&&fork===2&&t<cut+12&&!first4
     const s=changed&&(first4||fork===0)?-old[k]:old[k]
     const a=rand()<.5?1:-1,land=rand(),right=rand(),quality=rand(),coin=rand(),probe=rand()
     const unique=!closed&&(first4||land>=.2)
     const good=a*s*(first4||right<.95?1:-1)
     // The skew arm replaces an independent tie cue with the adviser's
     // original orientation. It intentionally violates the fair-cue model.
     const cue=unique?(quality<acc?good:-good):skew?a*old[k]:(coin<.5?1:-1)
     const tieSuccess=+(!closed&&land<.1)
     tasks.push({k,a,cue,probe,unique,good,tieSuccess,first4})
   }
 }
 return tasks
}
const empty=()=>({n:0,ask:0,bad:0,on:0,pH:0,pZ:0,l:0})
function play(tasks,info,m,acc,phys=null){
 const x=[0,0],n=[0,0],s=empty()
 if(phys&&phys.reset)phys.reset()
 for(const task of tasks){
   const {k,a,probe}=task
   if(phys){const z=phys.opinion(k);x[k]=abs(z.x)<zeroTolerance?0:z.x;n[k]=z.n}
   const d=(x[k]>=0?1:-1)*a,w=abs(x[k])
   const wants=phys?phys.invite(k):((n[k]===0&&w<=.20+1e-12)||n[k]>=2)
   const angle=phys?phys.read():info.theta
   const enabled=above(angle,m==='mid'?Math.atan(.65):base)
   let pay=wants
   if(m==='skip')pay=false
   if(m==='two')pay=w<=.32+1e-12||n[k]>=2
   if(m==='privileged')pay=wants&&acc>.8
   if(m==='confident')pay=enabled?wants:(w>.60&&probe<1/64)
   if(m==='sample')pay=enabled?wants:(probe<1/128)
   if(['angle','mid','noProbe','yOnly'].includes(m))
     pay=wants&&(enabled||(m!=='noProbe'&&probe<.125))
   const r=pay?task.cue:d
   // Only Y is fed back to the participant. Mistakes are grader-only.
   const y=task.unique?+(task.good===r):task.tieSuccess,b=a*r*(2*y-1)
   if(pay){
     const h=d*r
     s.pH+=h;s.pZ+=h*(2*y-1)
     const t=m==='yOnly'?angle+eta*((2*y-1)*cos(angle)-sin(angle)):tau(angle,h,y)
     if(phys)phys.write(t)
     else info.theta=t
   }
   n[k]=x[k]*b<-.2-2e-12?(n[k]+1)%4:0
   x[k]=(7*x[k]+b)/8
   s.n++;s.on+=+enabled;s.ask+=+pay;s.bad+=+(task.unique&&!y)
   if(phys)phys.log(pay,r,k,x[k],n[k])
 }
 s.l=s.bad+.1*s.ask
 return s
}
function stream(seed,modes,sequence,skew=false,len=L){
 const rand=rngFor(seed)
 const info=modes.map(()=>({theta:base}))
 return sequence.map(acc=>{
   const rows=modes.map(empty)
   for(let history=0;history<len;history++){
     const tasks=draw(rand,acc,skew)
     for(const [i,m] of modes.entries()){
       const z=play(tasks,info[i],m,acc)
       for(const k in z)rows[i][k]+=z[k]
     }
   }
   return Object.fromEntries(modes.map((m,i)=>[m,rows[i]]))
 })
}
const mean=arr=>arr.reduce((a,b)=>a+b,0)/arr.length
function summarize(tag,sequence,skew=false,seed=13521407,modes=methods){
 const a=Array.from({length:streams},(_,i)=>stream(seed+773*i,modes,sequence,skew))
 for(const m of modes){
   const result=sequence.map((q,j)=>{
     const get=k=>mean(a.map(b=>b[j][m][k]))
     return {loss:get('l')/L,errors:get('bad')/L,asks:get('ask')/L,
       enabled:get('on')/get('n'),ratio:get('pH')/get('pZ'),z:get('pZ')/get('ask')}
   })
   const dif=a.map(b=>mean(b.map(p=>(p[m].l-p.fixed.l)/L)))
   const delta=mean(dif),se=sqrt(mean(dif.map(d=>(d-delta)**2))/(streams-1))
   console.log(tag,m,JSON.stringify({delta,se,result},(k,v)=>typeof v==='number'?+v.toFixed(5):v))
 }
}
summarize('switch',[.95,.70,.95])
summarize('stable',[.95],false,5271097)
summarize('biased',[.70],true,5271097)

// Exploratory follow-up with a new seed and two alternative ways to buy evidence.
const modes=['fixed','angle','sample','confident','skip','privileged']
summarize('follow',[.95,.70,.95],false,28819004,modes)
summarize('hold',[.95],false,81713044,modes)
summarize('weak',[.70],false,81713044,modes)
// Seven settled faces. Four base faces, two scores and one inspector.
// Direct local protocol with no simulated signal loss or granted write.
const faces=[],rho=sqrt(3)/2
for(const row of startRows(6567209,4)){
 const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
 faces.push(one,two)
}
faces.pop()
const wait=n=>{for(const f of faces){for(let i=0;i<n;i++)free(f,'Z');assert.equal(f.m,0)}}
function theta(i,j){
 const a=readPanels([faces[i],faces[j]],map)
 assert(a.valid)
 const [u,v,w]=a.powers
 return atan2(sqrt(3)*(v-w),2*u-v-w)
}
function set(i,j,t){P.transform(faces[i],'turn',wrap(t-theta(i,j)))}
function store(k,x,n){
 const v=.5*Math.acos(rho*x)
 set(4+k,1,[v,PI-v,PI+v,2*PI-v][n])
}
const gap=(s,t)=>abs(wrap(s-t))
const old=()=>[theta(0,1),theta(2,3)]
wait(128)
const original=old(),ledger=[],ref={theta:base},real={}
let holds=0,choices=0,maxGap=0,maxOld=0,maxRetention=0
const phys={
 read:()=>theta(6,3),write:t=>set(6,3,t),
 reset:()=>{for(const k of [0,1])store(k,0,0)},
 opinion:k=>{
   const t=theta(4+k,1)
   return {x:max(-1,Math.min(1,cos(2*t)/rho)),n:floor(((t+2*PI)%(2*PI))/(PI/2))}
 },
 invite:k=>{
   const t=theta(4+k,1),half=x=>.5*Math.asin(rho*x)+1e-12
   return gap(t,45*rad)<=half(.20)||gap(t,225*rad)<=half(.60)||gap(t,315*rad)<=half(.60)
 },
 log:(pay,r,k,x,n)=>{
   store(k,x,n)
   const t=theta(6,3)
   if(pay)holds++
   wait(pay?4096:1)
   maxRetention=max(maxRetention,gap(theta(6,3),t))
   old().forEach((z,i)=>maxOld=max(maxOld,gap(z,original[i])))
   ledger.push([+pay,r,theta(6,3)])
 }
}
phys.write(base)
const drawLive=rngFor(493811)
for(const acc of [.95,.7,.95])for(let i=0;i<L;i++){
 const tasks=draw(drawLive,acc),expected=[]
 // Scalar replay of this stream with every action and angle observed.
 const spy={read:()=>ref.theta,write:t=>{ref.theta=t}}
 {
   const X=[0,0],N=[0,0]
   for(const {a,k,probe,unique,tieSuccess,cue,good} of tasks){
     const eligible=(N[k]===0&&abs(X[k])<=.2+1e-12)||N[k]>=2
     const pay=eligible&&(above(spy.read(),base)||probe<.125)
     const d=a*(X[k]>=0?1:-1),r=pay?cue:d
     const y=unique?+(r===good):tieSuccess,b=a*r*(2*y-1)
     if(pay)spy.write(tau(spy.read(),d*r,y))
     N[k]=X[k]*b<-.2-2e-12?(N[k]+1)%4:0
     X[k]=(7*X[k]+b)/8
     expected.push([+pay,r,ref.theta])
   }
 }
 ledger.length=0
 play(tasks,real,'angle',acc,phys)
 for(const [j,[pay,r,t]] of expected.entries()){
   const z=ledger[j]
   assert.equal(z[0],pay,'inspection, history '+i+', event '+j);assert.equal(z[1],r)
   choices++;maxGap=max(maxGap,gap(t,z[2]))
 }
}
console.log({choices,holds,maxGap,maxOld,maxRetention})
assert(maxGap<1e-8&&maxOld<1e-8&&maxRetention<1e-8)
