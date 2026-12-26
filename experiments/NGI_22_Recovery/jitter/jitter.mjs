// NGI 22 · one-tick changes to travel versus the observer's flight links.
// Reroute only the experimental 047 Exchange observer on the saved Z readings.
import {read,simulate,az,dist} from '../../NGI_18_Encounter/observer.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const N=5000,D=15,ABC=[0,1,2],mod=x=>(x+3)%3
function draws(seed,p) {
 let x=seed>>>0
 return Array.from({length:N},()=>((x=(Math.imul(1664525,x)+1013904223)>>>0)/4294967296)<p)
}
// delay[k] represents a change at departure k, independent of sensor erasures.
// In Exchange, the launch indicator and nearest letter depend only on Z and
// the mask. The sign and destination must be recomputed after each encounter.
function replay(frames,drop,delay) {
 const signs=[1,1],launch=[],view=[],grade=[]
 let altered=0,dueCount=0,coincident=0,seen=0,contact=0
 for(let t=0;t<N;t++){
    const f=frames[t],s=t%2
    assert.equal(f.g.mask,1+s)
    const j=f.out?.j
    let hit=null,n=0
    for(let d=14;d<=16;d++){
       const a=launch[t-d]
       if(!a||d!==a.delay)continue
       n++;dueCount++
       const allowed=!!(f.g.mask&(a.side>0?1:2))
       assert.equal(allowed,d===D)
       if(!allowed||j===undefined||dist(f.Z.angle,az(a.dest))>82+1e-9)continue
       assert(!hit);hit=a
    }
    if(n>1)coincident++
    const flip=+(!!hit&&hit.dest===j)
    if(flip)signs[s]*=-1
    if(j!==undefined){
       const d=delay?.[t]??D
       assert.equal(f.out.side,s?1:-1)
       launch[t]={t,j,side:f.out.side,delay:d,dest:mod(j-signs[s])}
       if(d!==D)altered++
    }
    if(!delay){
       assert.equal(!!hit,f.inReach);assert.equal(!!flip,f.flip)
       if(hit)assert.equal(hit.t,f.due.t)
       if(j!==undefined)assert.equal(launch[t].dest,f.out.dest)
       assert.equal(signs[0],f.lower);assert.equal(signs[1],f.upper)
    }
    contact+=+!!hit
    if(hit&&!drop[t]){
       const nearest=mod(Math.floor((f.Z.angle-30+1e-10)/120))
       const pins=ABC.filter(h=>dist(f.Z.angle,az(h))<=82+1e-9)
       view[t]={nearest,pins,flip}
       grade[t]=hit;seen++
    }
 }
 return {view,grade,altered,dueCount,coincident,seen,contact}
}
// Same 32 choices per tick as the NGI 22 pilot. 3 means absence.
const pre=[0,0],post=[0,0],src=[0,0,0,0],incoming=[0,0,0,0],dest=[0,0,0,0],flip=[0,0]
for(let x=0;x<32;x++){
 const q=x>>4,u=(x>>2)&3,j=x&3,b=1<<x,c=+(j===u&&j!==3)
 const p=q^c,d=j===3?3:mod(j-(2*p-1))
 pre[q]|=b;post[p]|=b;src[j]|=b;incoming[u]|=b;dest[d]|=b;flip[c]|=b
}
function choose(o,start){
 if(!o)return start?incoming[3]:-1
 let pins=0
 for(const u of o.pins)pins|=incoming[u]
 return start?0:pins&src[o.nearest]&flip[o.flip]
}
function listener(relax,checkParity){
 const M=31,state=new Int32Array(M),delay=new Uint8Array(M),queue=[]
 let first=0,t=-1,ok=true
 function send(i,j,from,to,extra=0){
    if(j<first||j>t||!ok)return
    const z=state[i%M],p=j%M
    let support=extra
    for(let u=0;u<from.length;u++)if(z&from[u])support|=to[u]
    const next=state[p]&support
    if(!next)ok=false
    else if(next!==state[p]){state[p]=next;queue.push(j)}
 }
 function push(o,d){
    assert(ok)
    t++;first=Math.max(0,t-M+1)
    if(checkParity&&o&&!(d%2))return ok=false
    delay[t%M]=d
    state[t%M]=choose(o,t<d)
    if(!state[t%M])return ok=false
    queue.push(t)
    if(t>=2)queue.push(t-2)
    if(t>=d)queue.push(t-d)
    while(ok&&queue.length){
       const i=queue.pop()
       send(i,i-2,pre,post);send(i,i+2,post,pre)
       // With physical losses, missing incoming can be consistent with any
       // earlier launch. This relaxation never supplies an arrival on its own.
       if(!relax||!(state[i%M]&incoming[3]))send(i,i-delay[i%M],incoming,dest)
       for(let a=14;a<=16;a++){
          const j=i+a
          if(j<=t&&delay[j%M]===a)send(i,j,dest,incoming,relax?incoming[3]:0)
       }
    }
    return ok
 }
 function sole(k){
    assert(ok&&k>=first&&k<=t)
    const v=state[k%M]
    let j=-1
    for(let h=0;h<=3;h++)if(v&src[h]){
       if(j>=0)return -1
       j=h
    }
    return j
 }
 return {push,sole}
}
// No failed component is queried. A newly unique answer remains provisional
// through t+15. An empty domain withdraws all provisional answers and locks
// the observer for the rest of the trajectory. Earlier releases are final.
function run(seed,env,arm,pick=-1,delta=0,relax=false,guard=false){
 const {view,grade,seen,contact,altered,coincident}=env
 const r={seed,arm,contact,seen,altered,coincident,selected:+(pick>=0),contradictions:0,parity:0,
    issued:0,wrongLetter:0,wrongSource:0,withdrawn:0,withdrawnWrong:0,
    released:0,finalWrongLetter:0,finalWrongSource:0,declined:0,disabled:0,
    choiceIssued:0,choiceWrongLetter:0,choiceWithdrawn:0,choiceReleased:0}
 const observer=listener(relax,guard)
 let live=true,pending=[]
 for(let t=0;t<N;t++){
    if(!live){if(view[t])r.disabled++;continue}
    const d=D+(t===pick?delta:0)
    if(!observer.push(view[t],d)){
       live=false;r.contradictions++;r.parity+=+(guard&&d%2===0)
       if(view[t])r.disabled++
       for(const a of pending)if(a.j<0)r.disabled++;else{
          r.withdrawn++;r.withdrawnWrong+=+a.wrong
          if(a.t===pick)r.choiceWithdrawn++
       }
       pending=[];continue
    }
    if(view[t])pending.push({t,k:t-d,j:-1})
    for(const a of pending){
       if(t-a.k<=30&&a.j===-1){
          const h=observer.sole(a.k)
          if(h<0)continue
          assert(h<=2)
          a.j=h;a.badLetter=h!==grade[a.t].j
          a.wrong=a.badLetter||a.k!==grade[a.t].t
          r.issued++;r.wrongLetter+=+a.badLetter;r.wrongSource+=+a.wrong
          if(a.t===pick){r.choiceIssued++;r.choiceWrongLetter+=+a.badLetter}
       }
    }
    while(pending.length&&(t===N-1||pending[0].t+15===t)){
       const a=pending.shift()
       if(a.j===-1)r.declined++
       else{
          r.released++;r.finalWrongLetter+=+a.badLetter;r.finalWrongSource+=+a.wrong
          if(a.t===pick)r.choiceReleased++
       }
    }
 }
 assert.equal(r.released+r.withdrawn,r.issued)
 assert.equal(r.finalWrongSource+r.withdrawnWrong,r.wrongSource)
 assert.equal(r.seen,r.disabled+r.declined+r.issued)
 if(relax||guard||arm==='clean')assert.equal(r.wrongSource,0)
 if(relax||arm==='clean')assert.equal(r.contradictions,0)
 if(guard)assert.equal(r.contradictions,r.selected)
 return r
}
const out=[]
for(const start of [15100,25100])for(let seed=start;seed<start+128;seed++){
 const {frames}=simulate(read(process.argv[2],seed).series,{origin:30})
 const drop=draws(seed+217081,.25),clear=replay(frames,drop)
 const eligible=[]
 for(let t=16;t<N-15;t++)if(clear.view[t])eligible.push(t)
 const pick=eligible.length?eligible[(seed*32833)%eligible.length]:-1
 out.push(run(seed,clear,'clean'),run(seed,clear,'cleanRelax',-1,0,true))
 for(const delta of [-1,1]){
    out.push(run(seed,clear,'assume'+(D+delta),pick,delta))
    out.push(run(seed,clear,'guard'+(D+delta),pick,delta,false,true))
 }
 // When a 15-tick flight is advanced or delayed, it cannot reach the other
 // end under this registration. Check both physical variants independently.
 const mask=draws(seed*16777619+101,.125)
 const shifted=[14,16].map(d=>replay(frames,drop,mask.map(b=>b?d:D)))
 assert.deepEqual(shifted[0].view,shifted[1].view)
 assert.deepEqual(shifted[0].grade,shifted[1].grade)
 for(const [i,g] of shifted.entries()){
    out.push(run(seed,g,'travel'+(14+2*i)),run(seed,g,'travelRelax'+(14+2*i),-1,0,true))
 }
}
const keys=Object.keys(out[0]),totals=[]
for(const arm of new Set(out.map(r=>r.arm))){
 const group=out.filter(r=>r.arm===arm)
 totals.push(Object.fromEntries(keys.map(k=>[k,k==='arm'?arm:k==='seed'?0:group.reduce((s,r)=>s+r[k],0)])))
}
const clean=totals[0]
assert.deepEqual([clean.contact,clean.seen,clean.released],[220844,165335,115782])
for(const [f,rows] of [['per-seed',out],['summary',totals]]){
 const csv=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(r=>r.join(',')).join('\n')+'\n'
 const path=new URL(f+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(path,csv)
 else assert.equal(readFileSync(path,'utf8').replaceAll('\r',''),csv)
}
console.log('Verified',out.length,'rows across',totals.length,'arms')
