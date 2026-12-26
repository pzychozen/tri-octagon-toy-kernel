// Six rotating 15-bit occupancy masks. No timestamps, payloads or flight records.
// Lower departures occur on even ticks, upper on odd under this fixed registration.
import {read,simulate} from '../../NGI_18_Encounter/observer.mjs'
import {writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const names='seed,due,contacts,exact,occupied,triples,slip1Detected,slip1Wrong,slip1Same,slip3Detected,slip3Wrong,slip3Same,unique,uniqueFull,allPossible,after3,after15,after60'
const L=15,rows=[],mask=(1<<L)-1
const hand=(bank,age)=>bank.findIndex(x=>x&(1<<(age-1)))
const signAt=t=>t%2?1:-1
function spin(bank,key){
 for(let i=0;i<3;i++)bank[i]=((bank[i]<<1)&mask)|+(i===key)
}
for(let seed=15100;seed<15228;seed++){
 const run=simulate(read(process.argv[2],seed).series,{origin:30})
 const outer=[0,0,0],inner=[0,0,0]
 let unique=0,uniqueFull=0,allPossible=0,due=0,contacts=0,ok=0,occupied=0,triples=0
 // Give this preparation an unknown offset between its two readout frames.
 const offset=(seed*7)%L, target=1<<((L-offset)%L)
 const rotate=(x,n)=>((x<<n)|(x>>>(L-n)))&mask
 const recovered=[0,0,0], observations=[]
 const controls=[[0,0,0],[0,0,0]]
 for(const f of run.frames){
   const a=hand(outer,L),b=hand(inner,L)
   assert.equal(a<0,b<0)
   assert.equal(a>=0,Boolean(f.due))
   if(a>=0){
     const direction=(b-a+3)%3===1?1:-1,origin=signAt(f.t-L)
     assert.notEqual(a,b)
     assert.deepEqual([origin,a,direction,b],[f.due.side,f.due.j,f.due.spin,f.due.dest])
     due++;contacts+=+f.inReach;ok++
     // At a real deadline, sample the inner dial one or three marks younger.
     // A missing mark or impossible same-letter route reveals a mismatch.
     for(const [i,k] of [1,3].entries()){
        const bad=hand(inner,L-k)
        controls[i][bad<0||bad===a?0:bad!==b?1:2]++
     }
   }
   {
     // Count consistent relative registrations with no content or time stamps.
     // A cyclic rotation must preserve occupancy and have disjoint same-letter marks.
     const A=outer[0]|outer[1]|outer[2], B=inner[0]|inner[1]|inner[2]
     let candidates=0,valid=0
     for(let shift=0;shift<L;shift++){
       const rot=x=>rotate(rotate(x,offset),shift)
       if(rot(B)!==A)continue
       if(outer.some((x,j)=>x&rot(inner[j])))continue
       valid|=1<<shift;candidates++
     }
     assert(candidates>=1 && (valid&target)!==0)
     observations.push(valid)
     if(observations.length>60)observations.shift()
     if(a>=0){
       for(const [index,n] of [3,15,60].entries()){
          const consistent=observations.slice(-n).reduce((x,y)=>x&y,mask)
          if(consistent===target)recovered[index]++
       }
       if(candidates===1){unique++;if(A===mask)uniqueFull++}
       if(candidates===L)allPossible++
       if(outer.every(x=>x!==0))triples++
     }
   }
   if(f.out)assert.equal(f.out.side,signAt(f.t))
   const j=f.out?.j??-1,k=j<0?-1:(j+f.out.spin+3)%3
   spin(outer,j);spin(inner,k)
   const A=outer[0]|outer[1]|outer[2],B=inner[0]|inner[1]|inner[2]
   assert.equal(A,B)
   occupied+=+(A===mask)
 }
 rows.push([seed,due,contacts,ok,occupied,triples,...controls.flat(),unique,uniqueFull,allPossible,...recovered])
}
const totals=rows.reduce((a,row)=>a.map((v,i)=>v+row[i]),rows[0].map(()=>0))
assert.deepEqual(totals.slice(1,4),[178587,119892,178587])
assert.deepEqual(totals.slice(-6),[119482,87812,0,163997,178481,178526])
const data=[names,...rows.map(r=>r.join(','))].join('\n')+'\n',file=new URL('dials.csv',import.meta.url)
if(process.argv.includes('--write'))writeFileSync(file,data)
else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),data)
console.log(names,totals.slice(1))
