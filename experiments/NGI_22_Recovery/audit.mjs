// Second implementation. Four states describe both signs just before an
// upper event. Each subsequent lower contact closes one round trip.
// No retrospective reads beyond the deadline and no truth data in match().
import {read,simulate} from '../NGI_18_Encounter/observer.mjs'
import {listener} from './mirror/mirror.mjs'
import {mod,save,ears,total} from './lower.mjs'
import assert from 'node:assert/strict'
const signs=[-1,1]
const index=(l,h)=>2*(l>0)+(h>0)
function match(t,a,b,mask){
 let after=0
 const edges=[]
 for(const l of signs)for(const high of signs){
   const from=1<<index(l,high)
   if(!(mask&from))continue
   const next=a?.turn?-l:l
   const incoming=t<=30?[null]:a?[mod(a.j-next)]:[null,0,1,2]
   for(const j of (b?[0,1,2]:[null,0,1,2])){
     if(b?.exit!=null&&j!==b.exit)continue
     for(const u of incoming){
        const change=+(j!==null&&j===u)
        const q=change?-high:high
        if(b&&mod(j-q)!==b.d)continue
        const to=1<<index(next,q)
        after|=to;edges.push({from,to,j,change})
     }
   }
 }
 return {edges,after}
}
function stream(local,wait){
 let mask=15
 const pending=[],answer=[]
 const consume=()=>{
   let viable=mask,letters=0,turns=0
   for(let n=pending.length-1;n>=0;n--){
     let prev=0
     for(const e of pending[n].edges)if(e.to&viable){
        prev|=e.from
        if(!n){letters|=1<<e.j;turns|=1<<e.change}
     }
     viable=prev
   }
   const {t}=pending.shift()
   if(local[t])answer.push({t,j:letters===1?0:letters===2?1:letters===4?2:null,change:turns===1?0:turns===2?1:null})
 }
 for(let t=16;t<local.length;t+=2){
   const x=match(t,local[t-30],local[t],mask)
   mask=x.after
   assert(mask,'contradiction')
   pending.push({t,edges:x.edges})
   if(pending.length*2>wait)consume()
 }
 while(pending.length)consume()
 return answer
}
const rows=[],examples=[]
for(const lo of [15100,25100,35100])for(let seed=lo;seed<lo+128;seed++){
 const {series,omega}=read(process.argv[2],seed)
 const {frames}=simulate(series,{origin:30})
 const local=ears(frames)
 const changeCount=frames.filter(f=>f.flip&&f.t%2===1).length
 for(const mode of ['pins','calibrated','accepted']){
   const scan=listener(mode)
   const obs=local.map((x,t)=>{
      if(!x||mode==='pins')return x
      const f=frames[t],packet=(mode==='accepted'&&f.verdict!=='received')?null:f.due.payload
      const r=scan({packet,change:x.turn,bearing:f.Z.angle,local:omega[t]},t)
      assert(!r.conflict)
      return {...x,exit:r.j}
   })
   for(const deadline of [0,2,14]){
     const result=stream(obs,deadline)
     const z={cohort:String(lo),seed,mode,deadline:String(deadline),seen:0,exits:0,wrong:0,actualFlips:changeCount,flips:0,holds:0,badEvent:0}
     for(const {t,j,change} of result){
       const k=t-15
       z.seen++
       if(j!==null){if(j===frames[t].due.j)z.exits++;else z.wrong++}
       if(change!==null){
         if(change!==+frames[k].flip)z.badEvent++
         else if(change)z.flips++
         else z.holds++
       }
       if(seed===15100&&t>=880&&t<=1020)examples.push({t,k,mode,deadline,arrival:obs[t].d,nearest:obs[t].j,exit:j??-1,change:change??-1,cone:obs[t].exit??-1,
            gradeExit:frames[k].out.j,gradeTurn:+frames[k].flip})
     }
     assert.equal(z.seen,local.filter(Boolean).length)
     assert.equal(z.wrong+z.badEvent,0)
     rows.push(z)
   }
 }
}
const table=[]
for(const cohort of ['original','fresh'])for(const mode of ['pins','calibrated','accepted'])for(const deadline of ['0','2','14']){
 const vals=rows.filter(r=>r.mode===mode&&r.deadline===deadline&&(cohort==='fresh')===(r.seed>=35100))
 assert.equal(vals.length,cohort==='fresh'?128:256)
 table.push({cohort,mode,deadline,...total(vals)})
}
for(const row of table)console.log(Object.values(row).join(' '))
const ref=table[5]
assert.deepEqual([ref.seen,ref.exits,ref.flips,ref.holds],[128069,124793,60277,62659])
save('audit',rows);save('tests',table);save('examples',examples)
