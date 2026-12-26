// A local Research 042 implementation using live relative angular boundaries.
// Eight storage faces (two opinions and six endpoints), plus one reference.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {rng,draw,street,forks} from '../../NGI_10_20261225/streets.mjs'
import {move,local,wrap} from '../../NGI_08_20261225/reader.mjs'
import {make,advance,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {deg,rho,zero,origin,counts,centers,choice,learn,act,turn,offset} from './bands.mjs'
const {PI,cos,floor,min,max,abs}=Math
const f=startRows(3361192,9).map(v=>make('fixed',v,0).pair[0])
const read=i=>local([f[i],f[0]])
let reads=0
const sense=i=>{reads++;return read(i)}
const totals={visits:0,audits:0,paid:0,bad:0,differences:0,holds:0,ticks:0,turns:0,endpointTurns:0,opinionTurnDegrees:0,edgeTurnDegrees:0,setupDegrees:0,heldDrift:0,maxDeltaScore:0,maxDeltaEdgeDeg:0,commonTurns:0,inactiveDelta:0,reads:0}
function write(i,t,setup=false){
 const delta=wrap(t-sense(i))
 move(f[i],delta)
 totals.turns++
 if(setup)totals.setupDegrees+=abs(delta)/deg
 else if(i>2){totals.edgeTurnDegrees+=abs(delta)/deg;totals.endpointTurns++}
 else totals.opinionTurnDegrees+=abs(delta)/deg
}
const index=n=>3+2*counts.indexOf(n)
function readEdges(n,reader=sense){
 return [0,1].map(j=>wrap(reader(index(n)+j)-centers[n]*deg)/deg)
}
function putEdges(n,edges,setup=false){
 for(const j of [0,1])write(index(n)+j,(centers[n]+edges[j])*deg,setup)
}
function decode(t){
 const n=floor(((t+2*PI)%(2*PI))/(PI/2))
 let x=cos(2*t)/rho
 if(abs(x)<1e-12)x=0
 return {x:min(1,max(-1,x)),n}
}
function paint(k,q,setup=false){write(1+k,(centers[q.n]+offset(q.x,q.n))*deg,setup)}
for(const n of counts)putEdges(n,[0,0],true)
function select(k,u){
 const t=sense(k+1),{x,n}=decode(t)
 const z=wrap(t-centers[n]*deg)/deg
 return {x,n,...choice(n,n===1?[0,0]:readEdges(n),z,u)}
}
function record(k,a,route,y,pick){
 const t=sense(k+1),q=decode(t)
 if(pick.audit){
   const e=readEdges(q.n),z=wrap(t-centers[q.n]*deg)/deg
   turn(e,z,pick.buy,y)
   putEdges(q.n,e)
 }
 learn(q,a,route,y)
 paint(k,q)
}
// The evaluator compares the registers with a scalar replay. Only one chosen
// outcome can reach the live update. Both alternatives stay inside the grader.
const ref=origin(),rand=rng(4156448),rotations=rng(600632),rows=[]
const schedule=[.95,.70,.95]
for(let b=0;b<schedule.length;b++)for(let j=0;j<6;j++){
 const h=6*b+j,ops=[zero(),zero()]
 paint(0,ops[0],true);paint(1,ops[1],true)
 const world=draw(13593341,h),fork=forks[floor(rand()*4)]
 for(const e of world.events){
   const u=rand(),r=street(e,fork,schedule[b])
   const {a}=r,k=e.k,q=ops[k],z=offset(q.x,q.n),ed=ref[q.n]
   const p=select(k,u),other=read(2-k)
   const s=choice(q.n,ed,z,u)
   const route=act(a,p.x,p.buy,p.buy?r.cue:null)
   const ctrl=act(a,q.x,s.buy,s.buy?r.cue:null)
   const y=+(r.both||r.good===route)
   if(p.n!==q.n||p.audit!==s.audit||p.buy!==s.buy||route!==ctrl){
     totals.differences++
     throw Error(JSON.stringify({h,i:totals.visits,p,q,u,z,ed,s,ctrl,route}))
   }
   record(k,a,route,y,p)
   if(s.audit)turn(ed,z,s.buy,y)
   learn(q,a,ctrl,y)
   const all=()=>f.slice(1).map((_,i)=>read(i+1)),before=all()
   const rotation=rotations()*2*PI-PI
   for(const triad of f)move(triad,rotation)
   totals.commonTurns+=f.length
   advance({pair:f},4096)
   totals.holds++;totals.ticks+=4096
   all().forEach((x,i)=>totals.heldDrift=max(totals.heldDrift,abs(wrap(x-before[i]))))
   totals.inactiveDelta=max(totals.inactiveDelta,abs(wrap(other-read(2-k))))
   for(const n of counts)for(const [i,x] of readEdges(n,read).entries()){
     totals.maxDeltaEdgeDeg=max(totals.maxDeltaEdgeDeg,abs(ref[n][i]-x))
   }
   for(const [i,v] of ops.entries()){
     const now=decode(read(i+1))
     assert.equal(v.n,now.n)
     totals.maxDeltaScore=max(totals.maxDeltaScore,abs(now.x-v.x))
   }
   totals.visits++;totals.audits+=p.audit;totals.paid+=p.buy;totals.bad+=!y&&!!r.good
   rows.push([h,e.t,k,a,p.x,p.n,+p.audit,+p.buy,route,y,...counts.flatMap(n=>readEdges(n,read))].join(','))
 }
}
totals.reads=reads
assert(totals.maxDeltaEdgeDeg<1e-8&&totals.maxDeltaScore<1e-10&&totals.heldDrift<1e-10&&totals.inactiveDelta<1e-10)
function emit(file,text){
 if(process.env.SHAPE_VERIFY)assert.equal(readFileSync(file,'utf8'),text)
 else writeFileSync(file,text)
}
emit('panel.json',JSON.stringify(totals,null,2)+'\n')
emit('panel.csv',['history,t,k,a,x,n,audit,paid,route,y,l0,r0,l2,r2,l3,r3',...rows,''].join('\n'))
console.log(totals)
