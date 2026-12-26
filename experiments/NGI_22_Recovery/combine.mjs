// A pin constraint still applies when the mirrored triad gives no unique exit.
import {read,simulate} from '../NGI_18_Encounter/observer.mjs'
import {listener} from './mirror/mirror.mjs'
import {upper,ears,save,total} from './lower.mjs'
import assert from 'node:assert/strict'
const rows=[],witness=[],both=[]
for(const lo of [15100,25100])for(let seed=lo;seed<lo+128;seed++){
 const {series,omega}=read(process.argv[2],seed)
 const {frames}=simulate(series,{origin:30})
 const local=ears(frames),seen=local.filter(Boolean).length
 const pins=upper(local,false,14)
 for(const mode of ['calibrated','pinOnly','accepted','registered']){
   const scan=listener(mode)
   const observations=local.map((a,t)=>{
     if(!a)return null
     const f=frames[t]
     const packet=(mode==='accepted'&&f.verdict!=='received')?null:f.due.payload
     const v=scan({bearing:f.Z.angle,change:a.turn,packet,local:omega[t]},t)
     assert.equal(v.d,a.d)
     return {...a,exit:v.j}
   })
   for(const wait of [0,2,14]){
     const inferred=upper(observations,false,wait)
     assert.equal(inferred.size,seen)
     const r={seed,mode,limit:String(wait),seen,exits:0,wrong:0,flips:0,holds:0,badEvent:0,withoutCone:0,synergy:0}
     for(const [t,u] of inferred){
        const x=observations[t],k=t-15,control=pins.get(t)
        if(x.exit!==null)assert.deepEqual([...u.pins],[x.exit])
        if(wait===14&&control.pins.size===1)assert.deepEqual([...u.pins],[...control.pins])
        if(u.pins.size===1){
          r.exits++;if(!u.pins.has(frames[t].due.j))r.wrong++
          if(x.exit===null){
             r.withoutCone++
             if(control.pins.size>1){
                r.synergy++
                if(mode==='calibrated'&&wait===14&&both.length<12)
                  both.push({seed,t,upperTick:k,upperExit:[...u.pins][0],letter:x.d,upperTurn:u.flips.size===1?[...u.flips][0]:-1})
             }
          }
        }
        if(u.flips.size===1){
           if(!u.flips.has(+frames[k].flip))r.badEvent++
           if(u.flips.has(1))r.flips++;else r.holds++
        }
        if(seed===15100&&mode==='calibrated'&&wait===14&&t<1210){
           witness.push({seed,t,k,localPin:x.j,heard:x.d,turn:+x.turn,fromPins:control.pins.size===1?[...control.pins][0]:-1,
             fromPacket:x.exit??-1,combined:u.pins.size===1?[...u.pins][0]:-1,reversal:u.flips.size===1?[...u.flips][0]:-1,
             gradeExit:frames[t].due.j,gradeTurn:+frames[k].flip})
        }
     }
     assert.equal(r.wrong+r.badEvent,0);rows.push(r)
   }
 }
}
const summary=[]
for(const mode of ['calibrated','pinOnly','accepted','registered'])for(const limit of ['0','2','14']){
  const stats=total(rows.filter(x=>x.mode===mode&&x.limit===limit))
  assert.equal(stats.seen,128069)
  summary.push({mode,limit,...stats})
}
save('combined',rows);save('summary',summary);save('example',witness);save('joint',both)
for(const r of summary)console.log(Object.values(r).join(' '))
console.log(both[0])
