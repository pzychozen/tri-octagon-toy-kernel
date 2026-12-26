
// Node 24, no dependencies. Input is a checkout of the research repository.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import {readFileSync} from 'node:fs'
const [dir='.',seed='0',noise='1e-9',phase='0']=process.argv.slice(2)
const src=s=>import(pathToFileURL(resolve(dir,s)).href)
const here='experiments/NGI_14_20261226/', prev='experiments/NGI_13_20261226/'
const {P,free,list,prep,states,write,read,hold,rng,gaps,drift,codes}=await src(here+'cells.mjs')
const {read:archive,label,order,shuffle,ci}=await src(prev+'common.mjs')
const {tape,planes}=await src(prev+'stream/wire.mjs')
const {target}=await src('notebook/TriOcta_Lab/web/portal-math.js')
const {link}=await src('experiments/NGI_07_20261225/gate/spring.mjs')
assert(Number.isInteger(+seed) && Number.isInteger(+phase) && +phase>=0 && Number.isFinite(+noise) && +noise>=0)
const direct=process.argv.includes('--direct')
const frozen=+seed===0 && +noise===1e-9 && +phase===0
const reference=new Map(readFileSync(resolve(dir,here+'contexts.csv'),'utf8')
 .trim().split('\n').slice(1).map(x=>x.split(',')).filter(a=>a[8]==='counters').map(a=>[+a[0],a]))
// The listener and calibration below are copied from NGI 14 contexts.mjs.
const {abs}=Math
// Compute proximity tracks of isolated impulses prior to evaluating the streams.
const paths=states[0].map(s=>[-1,1].map(y=>{
 const a=P.copy(s);P.transform(a,'scale',.01*y)
 return list(12,()=>{const g=P.gate(a.h);free(a,'Z');return g})
}))
const parityGap=Math.max(...[0,1].flatMap(i=>paths[i].flatMap((v,j)=>v.map((x,k)=>abs(x-paths[i+2][j][k])))))
assert(parityGap<1e-13)
// The spring sees the old sender position. Its approximately four-cycle free trace
// has only two distinguishable proximity classes. Use no impulse sign to find the class.
function listen(H,V,Z,guess,history){
 let bits=0
 for(let j=0;j<12;j++){
   const v=V[j+1]-.8*V[j]-.05*Z[j+1]+.3*(H[j]-target)
   if(abs(v+.1*(H[j]-target))<abs(v))bits|=1<<j
 }
 if(!bits)return {answer:guess,bits}
 let guess0=guess,guess1=guess
 for(let c=0;c<2;c++){
   let low=0,high=0,x=H[0],y=x,v=V[0],u=v
   const [lo,hi]=paths[c]
   for(let j=0;j<12;j++){
    const f=(bits>>j)&1
    v=.8*v+.05*Z[j+1]-(.30+.10*f*lo[j])*(x-target)
    u=.8*u+.05*Z[j+1]-(.30+.10*f*hi[j])*(y-target)
    x+=v;y+=u
    low+=(H[j+1]-x)**2+(V[j+1]-v)**2
    high+=(H[j+1]-y)**2+(V[j+1]-u)**2
   }
   history[c]+=Math.min(low,high)
   const a=low===high?guess:low<high?-1:1
   if(c===0)guess0=a;else guess1=a
 }
 return {answer:history[0]<=history[1]?guess0:guess1,bits}
}

const K=1200,masks=[0,1,2].map(j=>planes(label(j).map(x=>-x)))
const teachers=archive('teachers.csv').trim().split('\n').slice(1).map(l=>{
 const [h,fav,dir,p0,p1,p2,,,,,,...tail]=l.split(',').map(Number)
 return {h,fav,p:[p0,p1,p2],counts:tail.slice(0,3)}
})
// Bounded seven-tick error per run. Only registered counts enter the writer.
function minimum(t){
 const [i,j]=[0,1,2].sort((a,b)=>t[a]-t[b])
 return t[j]-t[i]>14?i:-1
}
for(const t of teachers)assert(t.p[minimum(t.counts)]===.05)
// Same 37 sites. Test the waist reflection and a half turn about the y axis.
const {G,C}=await src(prev+'common.mjs')
const baseO=[3,10,0],reflectZ=[4,11,7],rollY=[11,4,7]
const tests=(points,ends,tip)=>{
 const ok=ends.map((e,i)=>points.every((x,k)=>k===e||k===tip||
  G.dot(G.sub(points[e],x),G.sub(points[tip],x))>1e-11)?i:-1).filter(i=>i>=0)
 assert(ok.length<=1)
 return ok[0]??-1
}
const rolled=[]
for(let j=0;j<3;j++){
 const w=label(j).map(x=>-x)
 rolled.push(list(360,i=>{
   const theta=C.phase((i+.5)/360,w)/G.rad, v=G.sites(theta,.885)
   assert.equal(tests(v,baseO,19),masks[j][i])
   assert.equal(tests(v,reflectZ,24),masks[j][i])
   const z=tests(v,rollY,34)
   assert.equal(z,tests(G.sites(-theta,.885),baseO,19))
   return z
 }))
}
// A geometrically eligible switch with exact scheduled counts per route.
// Trade every second slot in each lower run for a previously dark slot of the upper run.
// Limit the transfer by available space and keep the displaced indices dark.
function balanced(lower,upper){
 const out=[...lower],ids=list(360,i=>i)
 for(let k=0;k<3;k++){
   const a=ids.filter(i=>lower[i]===k).filter((i,t)=>t%2)
   const b=ids.filter(i=>lower[i]===-1 && upper[i]===k)
   const n=Math.min(a.length,b.length)
   for(let t=0;t<n;t++){
     out[a[Math.floor(t*a.length/n)]]=-1
     out[b[Math.floor(t*b.length/n)]]=k
   }
 }
 assert.deepEqual(out.toSorted(),[...lower].toSorted())
 assert(out.every((v,i)=>v===-1||v===lower[i]||v===upper[i]))
 return out
}
// Allocate each original quota in blocks of at most six ticks on the union.
// Where both sides are available give the lower side priority.
function spread(lower,upper){
 const out=list(360,()=>-1)
 for(let k=0;k<3;k++){
   const q=lower.filter(v=>v===k).length
   const slots=list(360,i=>i).filter(i=>lower[i]===k||(lower[i]===-1&&upper[i]===k))
   const B=Math.ceil(q/6),M=slots.length
   for(let b=0;b<B;b++){
     const begin=Math.floor(b*M/B)
     const n=Math.floor((b+1)*q/B)-Math.floor(b*q/B)
     for(let u=0;u<n;u++)out[slots[begin+u]]=k
   }
 }
 assert.deepEqual(out.toSorted(),[...lower].toSorted())
 assert(out.every((v,i)=>v===-1||v===lower[i]||v===upper[i]))
 return out
}
// Keep the least served route fixed, exchange equal counts between the other two.
// Slot assignment fixed in advance for each of the three lessons.
function crossed(m,avoid,block){
 const c=[0,0,0]
 const p=m.map(v=>{
   if(v<0||v===avoid)return v
   const i=c[v]++
   return i<68 && Math.floor(i/block)%2===1?3-avoid-v:v
 })
 assert.deepEqual(p.toSorted(),[...m].toSorted())
 return p
}
// Time controls use permutations of all 360 slots per turn.
const plans={
 original:i=>i,
 backward:i=>359-i,
 reversePair:i=>i%2?360-i:i,
 halfPair:i=>(i+180*(i%2))%360,
 reverse6:i=>i%12<6?i:(365-i)%360,
 stagger3:i=>(i+120*(i%3))%360,
 stagger6:i=>(i+60*(i%6))%360,
 stagger12:i=>(i+30*(i%12))%360,
 fast2:i=>2*(i%180)+Math.floor(i/180),
 fast6:i=>6*(i%60)+Math.floor(i/60),
 fast12:i=>12*(i%30)+Math.floor(i/30),
 cross1:i=>i, cross6:i=>i, roll:i=>i, roll6:i=>i, fill:i=>i, balanced:i=>i, spread:i=>i, off:i=>i
}
const results=Object.entries(plans).map(([name,fn])=>{
 const perm=list(360,i=>fn((i+Number(phase))%360))
 assert.deepEqual(perm.toSorted((a,b)=>a-b),list(360,i=>i))
 const maps=masks.slice(0,3).map((m,j)=>{
   const arr=name.startsWith('cross')?crossed([...m],j,+name.slice(5)):m
   if(name==='spread') { const p=spread(m,rolled[j]);return perm.map(i=>p[i]) }
   if(name==='balanced') { const p=balanced(m,rolled[j]);return perm.map(i=>p[i]) }
   if(name==='fill')return perm.map(i=>m[i]===-1?rolled[j][i]:m[i])
   if(name==='roll6')return perm.map(i=>i%12<6?m[i]:rolled[j][i])
   return perm.map(i=>name==='off'?-1:name==='roll'&&i%2?rolled[j][i]:arr[i])
 })
 const scheduled=maps.map(m=>m.filter(v=>v>=0).length)
 const switches=maps.map(m=>m.filter((v,i)=>m[(i+359)%360]!==v).length)
 return {name,maps,switches,scheduled,byBatch:list(32,()=>0),right:0,hit:0,hitRight:0,
   ticks:0,emptyRight:0,maskMiss:0,late:0,lateRight:0}
})
for(let batch=0;batch<32;batch++)for(const [a,b] of codes){
 if(a===b)continue
 const h=batch*9+3*a+b, fav=3-a-b, delta=Number(seed)
 const get=(k,i)=>teachers.filter(t=>t.fav===fav&&t.p[k]===.05)[i%32]
 const trials=[get(a,batch),get(b,batch+13)]
 const lessons=trials.map(x=>minimum(x.counts));assert.deepEqual(lessons,[a,b])
 const u=rng(540815+h+delta),side=shuffle(list(40,i=>i%2),u)
 const input=tape({h:4201+h+delta,p0:.5,p1:.45},K)
 input.packets.forEach((p,i)=>p.route=order(trials[side[Math.floor(i/30)]].p,u()))
 const f=prep(771320+h+delta),g=gaps(f)
 write(f,'counters',lessons);hold(f,4096)
 assert.deepEqual(read(f,'counters'),lessons)
 // Seven cells evolve together. The six unforced faces are identical across all arms.
 // The Z-mode spring changes h and v only, so a single common oscillator path suffices.
 const sender=P.copy(states[0][input.ac]),base=f[3]
 const arms=results.map(r=>({r,b:P.copy(base),a:direct?P.copy(sender):null,scores:[0,0],right:0,ticks:0,
   H:new Float64Array(13),V:new Float64Array(13)}))
 const Z=new Float64Array(13)
 let t=0,j
 for(let i=0;i<K;i++){
   if(i%30===0){
     j=read(f,'counters')[side[i/30]]
     assert.equal(j,lessons[side[i/30]])
   }
   const p=input.packets[i]
   P.transform(sender,'scale',.01*p.sign)
   for(const x of arms){x.truth=0;if(direct)P.transform(x.a,'scale',.01*p.sign)}
   for(let n=0;n<=12;n++){
     const dx=+noise*input.X[t],dy=+noise*input.Y[t]
     Z[n]=base.z
     for(const x of arms){x.H[n]=x.b.h+dx;x.V[n]=x.b.v+dy}
     if(n===12)break
     const prox=P.gate(sender.h),tick=t%360
     for(const x of arms){
       const on=x.r.maps[j][tick]===p.route
       if(on){x.truth|=1<<n;x.ticks++}
       if(direct){link(x.a,x.b,on,'spring');continue}
       const d=x.b.h-target
       const force=on?-.1*d*prox:0
       x.force=-.30*d+force
     }
     link(sender,base,arms[0].r.maps[j][tick]===p.route,'spring')
     if(!direct)for(const x of arms){
       x.b.v=.8*x.b.v+.05*base.z+x.force
       x.b.h+=x.b.v
     }
     for(let k=0;k<7;k++)if(k!==3)free(f[k],'Z')
     t++
   }
   if(direct)for(const x of arms)assert.equal(x.b.z,base.z)
   assert.equal(arms[0].b.h,base.h);assert.equal(arms[0].b.v,base.v)
   for(const x of arms){
     const y=listen(x.H,x.V,Z,p.guess,x.scores),r=x.r
     const win=+(y.answer===p.sign)
     x.right+=win;r.byBatch[batch]+=win
     if(x.truth){r.hit++;r.hitRight+=win}else r.emptyRight+=win
     if(x.truth&4094){r.late++;r.lateRight+=win}
     if(y.bits!==x.truth)r.maskMiss++
   }
 }
 assert(drift(g,f)<1e-10&&f.every(s=>s.m===0))
 if(frozen){
   const row=reference.get(h)
   assert.equal(arms[0].right,+row[9]);assert.equal(arms[0].ticks,+row[10])
 }
 for(const x of arms){x.r.right+=x.right;x.r.ticks+=x.ticks}
}
const N=192*K, pct=(u,n=N)=>+(100*u/n).toFixed(4)
console.log({N,seed,noise,phase})
for(const r of results){
 const {name,right,hit,hitRight,emptyRight,ticks,maskMiss,late,lateRight}=r
 const lift=ci(r.byBatch.map((x,i)=>100*(x-results[0].byBatch[i])/(6*K))).map(x=>+x.toFixed(4))
 console.log(JSON.stringify({name,right,hit,hitRight,emptyRight,ticks,maskMiss,late,lateRight,
  accuracy:pct(right),coverage:pct(hit),seen:pct(hitRight,hit),unseen:pct(emptyRight,N-hit),
  active:pct(ticks,N*12),lift,switches:r.switches,scheduled:r.scheduled}))
}
