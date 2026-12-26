// Only lower reception times, bearing and transition enter the observer.
// No upper samples, absolute poles, departure ledger or payload.
import {read,simulate,az,dist} from '../NGI_18_Encounter/observer.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
export const mod=x=>((x%3)+3)%3
export const near=a=>mod(Math.floor((a-30+1e-10)/120))
export function listen(angle,turn){
 const j=near(angle)
 const d=turn?j:[0,1,2].find(i=>j!==i&&dist(angle,az(i))<=82+1e-9)
 assert(d!==undefined)
 return {j,d,turn}
}
export function ears(frames){
 let last=1
 return frames.map((f,t)=>{
    if(t%2||!f.inReach)return null
    const turn=last!==f.lower
    last=f.lower
    return listen(f.Z.angle,turn)
 })
}
export function save(name,rows){
 const keys=Object.keys(rows[0])
 const s=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 const file=new URL(name+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(file,s)
 else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),s)
}
export function total(rows){
 return Object.fromEntries(Object.keys(rows[0]).filter(k=>typeof rows[0][k]==='number'&&k!=='seed').map(k=>[k,rows.reduce((s,r)=>s+r[k],0)]))
}
const signs=[-1,1]
// The unknown LOWER starting sign is held fixed for each branch.
// Advance the UPPER sign in two-tick steps. If no lower contact was seen
// at t-30 it might still have launched. Preserve every such possibility.
export function upper(input,known,wait){
 const n=input.length,parity=[]
 let held=1
 for(const a of input){if(a?.turn)held*=-1;parity.push(held)}
 const records=new Map()
 for(const initial of known?[1]:signs){
    let before=new Set(signs)
    const queue=[]
    for(let t=16;t<n;t+=2){
       const a=input[t-30],now=input[t],u=a?mod(a.j-initial*parity[t-30]):null
       const choices=[]
       for(const q of before)for(const p of signs){
          const j=now?mod(now.d+p):null
          if(now&&now.exit!=null&&now.exit!==j)continue
          if(q!==p&&t<=30)continue // pre-step Z at tick 0 is zero
          if(a&&now&&((j===u)!==(p!==q)))continue
          choices.push({q,p,j,flip:+(p!==q)})
       }
       before=new Set(choices.map(r=>r.p))
       if(!before.size)break
       queue.push({t,choices})
       if(queue.length>1+Math.floor(wait/2))queue.shift()
       let legal=before
       for(let h=queue.length-1;h>=0;h--){
          const item=queue[h],i=item.t
          const paths=item.choices.filter(e=>legal.has(e.p))
          legal=new Set(paths.map(e=>e.q))
          if(!input[i])continue
          // Save each event only at its last allowed deadline.
          if(t+2<n&&t-i+2<=wait)continue
          if(!records.has(i))records.set(i,{pins:new Set(),flips:new Set()})
          const r=records.get(i)
          for(const edge of paths){r.pins.add(edge.j);r.flips.add(edge.flip)}
       }
    }
 }
 return records
}
function grade(seed,frames,input,known,wait){
 const z={seed,lowerStart:known?'positive':'unknown',limit:String(wait),seen:0,exits:0,wrong:0,flips:0,holds:0,falseEvent:0}
 const results=upper(input,known,wait)
 for(const [t,r] of results){
   z.seen++
   if(r.pins.size===1){if(r.pins.has(frames[t].due.j))z.exits++;else z.wrong++}
   if(r.flips.size===1){
     if(!r.flips.has(+frames[t-15].flip))z.falseEvent++
     else if(r.flips.has(1))z.flips++
     else z.holds++
   }
 }
 assert.equal(z.seen,input.filter(Boolean).length)
 assert.equal(z.wrong+z.falseEvent,0)
 return z
}
if(import.meta.main){
 const rows=[]
 for(const lo of [15100,25100])for(let seed=lo;seed<lo+128;seed++){
    const {frames}=simulate(read(process.argv[2],seed).series,{origin:30})
    const obs=ears(frames)
    for(const known of [false,true])for(const wait of [0,2,14])rows.push(grade(seed,frames,obs,known,wait))
 }
 for(const start of ['unknown','positive'])for(const w of [0,2,14]){
    const summary=total(rows.filter(x=>x.lowerStart===start&&+x.limit===w))
    assert.equal(summary.seen,128069)
    console.log(start,w,summary)
 }
 save('lower',rows)
}
