// Offline Node 24 checks. The recorded run and the placement model are read-only.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {simulate, path, ledger} from '../web/return-flow.js'
import {makeLayer, makeGrid, gridDefault, layerFrame} from '../web/return-draw.js'
import {contact, createImpacts} from '../web/return-draw.js'

const plus=(a,b)=>a.map((x,i)=>x+b[i])
const minus=(a,b)=>a.map((x,i)=>x-b[i])
const scale=(a,t)=>a.map(x=>t*x)
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const norm=a=>Math.hypot(...a)
const distance=(a,b)=>norm(minus(a,b))
const energy=(a,b)=>(dot(a,a)+dot(b,b))/2
const near=(a,b,eps=1e-9)=>assert.ok(Math.abs(a-b)<=eps,a+' differs from '+b+' by more than '+eps)
function same(a,b,eps){
  assert.equal(a.length,3)
  a.forEach((v,k)=>near(v,b[k],eps))
}

// Both endpoints are disjoint. A test that checks only the sampled centers misses the impact.
const zero=[0,0,0],left=[-2,0,0],right=[2,0,0]
// StackContact.grazing_filter. The real crossing is inside the near-tangent
// suppression band. Increasing the diameter farther clears that band.
const nearGraze = d => contact([-1,1,0],[1,1,0],zero,zero,d,.9)
assert.equal(nearGraze(1+1e-15),null)
const resolvedDiameter=1+1e-8
const resolved=nearGraze(resolvedDiameter)
assert.ok(resolved && resolved.time<.5)
near(resolved.time,(1-Math.sqrt(resolvedDiameter**2-1))/2)
for(const e of [0,.4,1]){
  const h=contact(left,right,right,left,1,e)
  near(h.time,3/8)
  same(h.point,zero)
  same(h.a,[-4*e,0,0])
  same(h.b,[4*e,0,0])
}
for(const args of [
  [left,right,[0,0,1.01],[0,0,1.01]], // screen crossing with different depth
  [left,right,[0,1,0],[0,1,0]],       // tangent
  [left,[-1.01,0,0],zero,zero],        // entry is after this step
  [[-1,0,0],left,zero,zero],            // touching, moving apart
  [[-.7,0,0],left,zero,zero],           // overlap, moving apart
  [[-.7,0,0],[.3,0,0],zero,[1,0,0]],    // same velocity
  [zero,zero,zero,zero]
]) assert.equal(contact(...args,1,.9),null)
for(const [from,to,time] of [[-2,-1,1],[-1,0,0],[-.8,.2,0]]){
  const h=contact([from,0,0],[to,0,0],zero,zero,1,1)
  near(h.time,time)
  same(h.point,[(from+time)/2,0,0])
  same(h.a,zero)
  same(h.b,[1,0,0])
}

// Construct known contacts instead of reusing the solver's quadratic formula.
// A positive closing speed at the specified time makes it the first root.
let state=2407
const random=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296)
const vector=()=>Array.from({length:3},()=>2*random()-1)
const trials=512
for(let i=0;i<trials;i++){
  const seed=vector(),n=scale(seed,1/norm(seed)),q=vector()
  const tangent=minus(q,scale(n,dot(q,n)))
  const center=vector(),v=vector(),speed=.1+3*random()
  const time=.01+.98*random(),diameter=.03+.45*random(),e=[0,1,random()][i%3]
  const a=minus(center,scale(n,diameter/2)),b=plus(center,scale(n,diameter/2))
  const half=scale(plus(tangent,scale(n,speed)),.5)
  const va=plus(v,half),vb=minus(v,half)
  const sweep=(p,u)=>[minus(p,scale(u,time)),plus(p,scale(u,1-time))]
  const A=sweep(a,va),B=sweep(b,vb)
  const h=contact(...A,...B,diameter,e)
  assert.ok(h,'missed constructed impact '+i)
  near(h.time,time)
  same(h.point,center)
  same(plus(h.a,h.b),plus(va,vb))
  same(minus(h.a,h.b),minus(tangent,scale(n,e*speed)))
  near(energy(va,vb)-energy(h.a,h.b),(1-e*e)*speed*speed/4)
  const rev=contact(...B,...A,diameter,e)
  near(rev.time,h.time)
  same(rev.point,h.point)
  same(rev.a,h.b)
  same(rev.b,h.a)
}
console.log('Passed swept contact, glancing impacts, tangency, overlap, depth, energy and momentum across',trials,'3D cases.')

// Use the actual recorded Seed 24 replay. A layer is a copy of that single ledger.
const {series}=JSON.parse(readFileSync(new URL('../runs/20261224-221506-46baac/result.json',import.meta.url)))
const s=simulate(series)
assert.equal(s.n,5000)
const before=JSON.stringify(s),csv=ledger(s)
const config={radius:.10,bounce:.9}
const pair=makeGrid({...gridDefault,nx:2,ny:1,nz:1}).layers
const saved=JSON.stringify(pair)
const lo=pair.find(l=>l.x<0),hi=pair.find(l=>l.x>0)
for(const settings of [{radius:0},{radius:Infinity},{bounce:-.1},{bounce:1.1}])
  assert.throws(()=>createImpacts(s,pair,settings))
const nominal=(layer,start,t)=>layerFrame(layer,t,s.p.period).place(path(s.frames[start].out,(t-start)/s.p.delay))
const seed=(frame,id,start)=>{
  const found=frame.seeds.filter(q=>q.id===id && q.start===start)
  assert.equal(found.length,1,'expected one launch at '+start+' on layer '+id)
  return found[0]
}
const pairSim=createImpacts(s,pair,config)
const initial=pairSim.at(14)
assert.equal(initial.events.length,0)
for(const l of pair)for(const launch of s.paths.filter(o=>o.t<14)){
  const q=seed(initial,l.id,launch.t)
  same(q.guide,nominal(l,launch.t,14))
  same(q.point,q.guide)
}

// A direct guide scan gives this first encounter. Bracket it using the original curved paths.
const gap=t=>distance(nominal(lo,4,t),nominal(hi,11,t))
assert.ok(gap(14.4)>2*config.radius && gap(14.55)<2*config.radius)
assert.equal(pairSim.next(0,14.4),null)
const first=pairSim.next(0)
assert.ok(first && first.time>14.4 && first.time<14.55)
assert.deepEqual(new Set(first.ids),new Set([lo.id,hi.id]))
assert.deepEqual(first.starts,first.ids.map(id=>id===lo.id?4:11))
same(first.point,scale(plus(nominal(lo,4,first.time),nominal(hi,11,first.time)),.5),.01)
assert.equal(pairSim.at(first.time-1e-5).count,0)
const meeting=pairSim.at(first.time)
const [p,q]=first.ids.map((id,i)=>seed(meeting,id,first.starts[i]).point)
near(distance(p,q),2*config.radius)
same(scale(plus(p,q),.5),first.point)
assert.equal(meeting.count,1)
assert.equal(meeting.events.length,1)
const later=pairSim.next(first.time)
assert.ok(later && later.time>first.time)
const after=pairSim.at(15),snapshot=structuredClone(after)
assert.ok(after.events.some(ev=>Math.abs(ev.time-first.time)<1e-8))
for(const [l,t] of [[lo,4],[hi,11]]){
  const q=seed(after,l.id,t)
  same(q.guide,nominal(l,t,15))
  assert.ok(distance(q.point,q.guide)>1e-4,'impact should deflect each seed')
}
const a=seed(after,lo.id,4),b=seed(after,hi.id,11)
near(distance(a.guide,b.guide),.02519169624605)
assert.ok(distance(a.point,b.point)>distance(a.guide,b.guide))
assert.ok(a.trail.length>0)
same(a.trail.at(-1),seed(pairSim.at(15-2/pairSim.rate),lo.id,4).point)
// Before the next hit, the normal kick scales as 1 + restitution.
for(const bounce of [0,.5,1]){
  const shot=seed(createImpacts(s,pair,{...config,bounce}).at(15),lo.id,4)
  same(minus(shot.point,shot.guide),scale(minus(a.point,a.guide),(1+bounce)/(1+config.bounce)))
}
assert.ok(!pairSim.at(17).events.some(ev=>ev.time===first.time))
const end=4+s.p.delay
const returning=seed(pairSim.at(end-.01),lo.id,4)
same(returning.point,nominal(lo,4,end),.02)
assert.ok(!pairSim.at(end+1).seeds.some(q=>q.id===lo.id && q.start===4))
pairSim.at(80)
pairSim.at(2)
assert.deepEqual(pairSim.at(15),snapshot)
assert.deepEqual(createImpacts(s,pair,config).at(15),snapshot)
assert.deepEqual(pairSim.next(0),first)
const partitioned=createImpacts(s,[...pair].reverse(),config)
let reached=0
while(!partitioned.seek(15,0)){
  assert.ok(partitioned.tick>reached && partitioned.tick<15)
  reached=partitioned.tick
}
assert.deepEqual(partitioned.at(15),snapshot)
const future=structuredClone(partitioned.at(66.8))
partitioned.at(102)
assert.deepEqual(partitioned.at(66.8),future)

// A common rigid transform changes where a collision happens, never the time.
const transformed=pair.map(l=>({...l,x:1.3,y:l.x-.7,z:2.2,turn:90}))
const rotated=createImpacts(s,transformed,config).next(0)
near(rotated.time,first.time)
same(rotated.point,[1.3-first.point[1],first.point[0]-.7,first.point[2]+2.2])

// Layers separated in Z still cross in a top projection. No inter-layer force is allowed.
const distant=[lo,{...hi,z:3}]
const separated=createImpacts(s,distant,config)
assert.equal(separated.next(0),null)
for(const t of [14,15,16,31]){
  const frame=separated.at(t)
  assert.equal(frame.events.length,0)
  for(const q of frame.seeds)same(q.point,q.guide)
}
const solo=makeLayer(7,{x:1.2,y:-.3,z:.5,scale:.75,roll:32,tilt:-15,turn:60,spin:.25})
const single=createImpacts(s,[solo],config)
assert.equal(single.next(0),null)
same(seed(single.at(14),solo.id,4).point,nominal(solo,4,14))
for(const inactive of [{visible:false},{torus:false}]){
  const muted=createImpacts(s,[lo,{...hi,...inactive}],config)
  assert.equal(muted.next(0),null)
  assert.ok(muted.at(15).seeds.every(q=>q.id===lo.id))
}

// A shifted layer pauses at the last available sample, even on a short recording
// that ends mid-flight. Advancing the global cursor must not expire frozen seeds.
const short=simulate(series,{},16)
const frozen=createImpacts(short,[makeLayer(1,{offset:13})],config)
assert.equal(short.last.flying,7)
for(const t of [2,5,6,10,15]){
  const frame=frozen.at(t)
  assert.equal(frame.seeds.length,short.last.flying)
  for(const o of short.paths)same(seed(frame,1,o.t).point,path(o,(15-o.t)/short.p.delay))
}

// Projection folding in the renderer must not merge physically distinct sites.
const grid=makeGrid().layers
const lattice=createImpacts(s,grid,config)
near(lattice.next(0).time,first.time)
const contacts=lattice.at(15).events.filter(ev=>Math.abs(ev.time-first.time)<1e-8)
assert.equal(new Set(contacts.map(ev=>[...ev.ids].sort((a,b)=>a-b).join(','))).size,18)
assert.equal(new Set(contacts.map(ev=>Math.round(ev.point[2]*100))).size,3)
assert.equal(JSON.stringify(pair),saved)
assert.equal(JSON.stringify(s),before)
assert.equal(ledger(s),csv)
console.log('Passed Seed 24 replay, guides, deflection, return, seeking, transforms, depth-separated controls, 27 layers and immutable ledger.')
