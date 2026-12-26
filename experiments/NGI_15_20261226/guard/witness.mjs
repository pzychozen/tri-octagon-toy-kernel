// Optional fifth coordinate. The four-symbol predictor and bank do not use it.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {prepare,replace,read,counter,put,rollback,audit} from './prepare.mjs'
import {wait,turn,third,chart} from '../../NGI_14_20261226/relay/receiver.mjs'
import {P} from '../../NGI_13_20261226/common.mjs'
const mod=x=>(x%3+3)%3
const check=([a,b,v,m])=>mod(a+b+v-m)
const valid=f=>{
 const r=read(f)
 return r[2]>=0&&check(r)===counter(f,5,1)
}
// Only justified if a changed phase symbol is already known to be the sole
// fault. Apply the same rule to a damaged parity digit as a negative control.
function inferVote(f){
 const [a,b,,m]=read(f)
 return mod(counter(f,5,1)-a-b+m)
}
function fault(f,i,dir){
 if(i===7)turn(f,dir*third)
 else f[i].counter=(f[i].counter+12+4*dir)%12
}
const rows=[]
for(let h=0;h<192;h++){
 const {s,g,layout,old,f}=prepare(h)
 const t=h%81,request=[Math.floor(t/27),Math.floor(t/9)%3,Math.floor(t/3)%3,t%3-1]
 replace(f,request)
 const [a,b,v]=request
 const oldChart=+(chart(f)===mod(a+b))
 const raw=+valid(f)
 const shift=put(f,5,1,check(read(f)))
 assert(valid(f))
 wait(f,4096)
 assert(valid(f))
 audit(s,g,layout,old)
 rollback(s,g,layout,old)
 assert.deepEqual(read(f),request)
 assert(valid(f))
 const copy=()=>f.map(P.copy)
 let singles=0,pairs=0,forged=0,wrongRepair=0,restored=0
 for(let i=1;i<=7;i++)for(const dir of [-1,1]){
   const q=copy()
   fault(q,i,dir)
   assert(!valid(q))
   singles++
   if(i===7){
     assert.equal(inferVote(q),v)
     restored++
   }
   if(i===5){
     const wrong=inferVote(q)
     assert.notEqual(wrong,v)
     replace(q,[a,b,wrong,request[3]])
     assert(valid(q))
     wrongRepair++
   }
   for(let j=i+1;j<=7;j++)for(const d of [-1,1]){
     const u=copy()
     fault(u,i,dir);fault(u,j,d)
     if(valid(u)){
       assert.notDeepEqual(read(u),request)
       forged++
     }
     pairs++
   }
 }
 assert(singles===14&&pairs===84&&forged===42)
 rows.push({h,t,oldChart,raw,shift,singles,pairs,forged,restored,wrongRepair})
}
assert.equal(new Set(rows.map(r=>r.t)).size,81)
const keys=Object.keys(rows[0])
const csv=[keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(',')),''].join('\n')
const path=new URL('witness.csv',import.meta.url)
if(process.env.GUARD15_WRITE==='1')writeFileSync(path,csv)
else assert.equal(readFileSync(path,'utf8').replaceAll('\r',''),csv)
console.table(Object.fromEntries(keys.slice(2).map(k=>[k,rows.reduce((n,r)=>n+(k==='shift'?+!!r[k]:r[k]),0)])))
