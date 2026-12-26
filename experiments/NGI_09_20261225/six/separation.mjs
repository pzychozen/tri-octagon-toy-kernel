// Integer lower bound for the continuous 12-way separation problem.
// Evaluate grid cosines using exact rationals, then cover the unit cells.
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const P=3141592654n,Q=1000000000n,S=100000n
const cache=new Map()
function signal(angle,eighths){
 const deg=Math.abs((((angle+180)%360)+360)%360-180)
 const k=deg*10+eighths
 if(cache.has(k))return cache.get(k)
 // cos x to degree 26 by exact rational recurrence. x=(P/Q)*deg/180
 const x2=(P*BigInt(deg))**2n,v2=(Q*180n)**2n
 let a=1n,b=1n
 for(let n=26n;n>0n;n-=2n){
   b*=v2*n*(n-1n)
   a=b-x2*a
 }
 const h=Number(a*S*150n*BigInt(eighths)*Q/(b*8n*P))
 assert(Number.isSafeInteger(h))
 cache.set(k,h)
 return h
}
function solve(reference){
 const table=Array.from({length:360},(_,w)=>Array.from({length:6},(_,j)=>signal(
  (j<3?w:(reference?0:2*w)+30)-120*j,j<3?6:3)))
 let minimum=Infinity,orientation
 const cases=[]
 for(const d of [1,-1])for(let s=0;s<6;s++){
   if(d===1&&s===0)continue
   const reindex=table.map(y=>y.map((_,k)=>y[(s+6+d*k)%6]))
   let best=Infinity,p,q
   for(let i=0;i<360;i++)for(let j=0;j<360;j++){
     let diff=0
     for(let k=0;k<6;k++){
       diff=Math.max(diff,Math.abs(table[i][k]-reindex[j][k]))
       if(diff>=best)break
     }
     if(diff<best){best=diff;p=i;q=j}
   }
   const row={s,d,minTicks:best/Number(S),p,q}
   cases.push(row)
   if(best<minimum){minimum=best;orientation=row}
 }
 // Bound in ticks at a 150-update sector period, in units of 1e-5 tick.
 // Subtract two units at each endpoint and the full cell Lipschitz loss.
 const certified=minimum-4-62500
 assert(certified>=750000)
 return {cases,orientation,certifiedAt150:certified/Number(S),uniformLower:7.125}
}
const result={half:solve(false),reference:solve(true)}
console.table(Object.values(result).map(q=>({...q.orientation,lowerAt150:q.certifiedAt150})))
writeFileSync('separation.json',JSON.stringify(result,null,2)+'\n')
