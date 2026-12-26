// NGI 23. Direction comparisons on a 15-tick local pin display.
// Geometry adapter sees only visible lower launches. No truth in the reader.
import assert from 'node:assert/strict'
import {edge,mod,N,S} from './pilot/gaps.mjs'
import {path,az} from '../../notebook/TriOcta_Lab/web/return-flow.js'
const dot=(j,a=0)=>{const x=(az(j)+a)*Math.PI/180;return [Math.cos(x),Math.sin(x)]}
const rotate=([x,y],a)=>{const [c,s]=dot(0,a-90);return [c*x-s*y,s*x+c*y]}
function cross([x,y],[u,v]){
 const a=x*v-y*u
 return Math.abs(a)<1e-10?0:Math.sign(a)
}
export function sensor(f){
 // The existing labelled destination mark is scheduled at departure.
 // Two other readings come from the rendered track, not that mark.
 const o=f.out
 assert(o&&o.side===-1&&f.inReach)
 return {t:f.t,j:o.j,k:mod(o.j+o.spin),p1:path(o,1/15).slice(0,2),p2:path(o,2/15).slice(0,2)}
}
const write=(b,code)=>{for(let i=0;i<3;i++)b[i]=((b[i]<<1)&32767)|(code>>i&1)}
const read=(b,age)=>b.reduce((s,w,i)=>s|((w>>(age-1)&1)<<i),0)
const label=code=>[1,2,4].indexOf(code)
const one=j=>1<<j
// At the decision time a contact may have age 1..15. Read before advancing.
// Two masks per pin for the scheduled observer. One mask per pin for the
// alternative trajectory code. Only surviving contacts write marks.
// One shared epoch per version. For trajectory marks the whole clock is
// sampled two ticks later. Never align a late current read with an early write.
export function clock(samples,rotation=0,slip=0){
 const from=[0,0,0],to=[0,0,0],face=[0,0,0]
 const stamps=Array(N).fill(null)
 const onContact=[0,0,0],latched=Array(N).fill(null)
 let next=0
 for(const {t,j,k,p1,p2} of samples){
   // next just advances an input tape of nulls. Find the last mark
   // by reading the occupied bits directly, without a stored timestamp.
   for(;next<t;next++){write(from,0);write(to,0);write(face,0)}
   const occ=from[0]|from[1]|from[2]
   const held=occ!==0,dt=32-Math.clz32(occ&-occ)
   const sign=cross(dot(j,rotation),dot(k,rotation))
   const turn=cross(rotate(p1,rotation),rotate(p2,rotation))
   assert.equal(sign,turn)
   assert.equal(cross(dot(j),p1),0)
   const mark=one(j),w=turn>0?mark:7^mark
   if(held){
     const old=label(read(from,dt)),dest=label(read(to,dt)),code=read(face,dt)
     assert(old>=0&&dest>=0&&old!==dest)
     const past=cross(dot(old,rotation),dot(dest,rotation+slip))
     const dir=label(code)>=0?1:-1
     assert.equal(label(dir>0?code:7^code),old)
     const changed=past?+(sign!==past):null
     if(!slip)assert.equal(changed,+(turn!==dir))
     // The rolling value is the only orientation used. Extra fields grade controls.
     stamps[t]={dt,old,dest,changed,late:+(turn!==dir),strict:dt+2<=15?+(turn!==dir):null}
   }
   write(from,mark);write(to,one(k));write(face,w)
   next=t+1
   // A third *alternative* ring. Its age unit is a surviving contact.
   // This changes the write rule. No mark expiry during long silences.
   const mostRecent=read(onContact,1)
   if(mostRecent)latched[t]=+(turn!==(label(mostRecent)>=0?1:-1))
   write(onContact,w)
 }
 stamps.latched=latched
 return stamps
}
// Collapse unobserved lower transitions onto the NEXT observed endpoint.
// When a is absent its lower sign cannot constrain the upper transition in
// pilot.edge. The lower bit stays at the last visible reference. At the next
// a, permit either net turn unless there is a comparison or no missed slot.
// These masks are for exits. Their lower-bit history must NOT be interpreted
// as the instantaneous sign at hidden ticks.
const spread=Array.from({length:16},(_,m)=>[0,1,2,3].reduce((s,i)=>s|((m>>i&1)*15<<(4*i)),0))
const dst=m=>(m|m>>4|m>>8|m>>12)&15
export function infer(obs,links,wait=14){
 const choices=new Uint16Array(N),reach=new Uint16Array(N),out=new Uint16Array(N)
 let live=15,last=-1
 for(let t=S;t<N;t+=2){
   const s=t-30,a=obs[s],b=obs[t]
   let m
   if(!a)m=edge(t,null,b)[0]
   else{
     const flag=last<0||s-last===2?+a.turn:links[s]
     const opt=turn=>edge(t,{...a,turn},b)[0]
     m=flag==null?opt(true)|opt(false):opt(!!flag)
     last=s
   }
   choices[t]=m
   reach[t]=m&spread[live]
   live=dst(reach[t])
   assert(live)
 }
 for(let t=S;t<N;t+=2)if(obs[t]){
   let next=15
   for(let u=Math.min(N-2,t+wait);u>t;u-=2){
     const m=choices[u]&(next*0x1111)
     next=+(!!(m&15))|2*!!(m&240)|4*!!(m&3840)|8*!!(m&61440)
   }
   out[t]=reach[t]&(next*0x1111)
   assert(out[t])
 }
 return out
}
export function exhaust(){
 let tests=0
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(const i of [-1,1])for(const j of [-1,1]){
   for(const g of [2,12,14,15,16,18,46]){
     const mock=(t,x,v)=>sensor({t,inReach:true,out:{j:x,spin:v,side:-1}})
     const r=clock([mock(24,a,i),mock(24+g,b,j)],73.7)[24+g]
     assert.equal(r?.changed??null,g<=15?+(i!==j):null)
     assert.equal(r?.strict??null,g<=13?+(i!==j):null)
     tests++
   }
 }
 return tests
}
