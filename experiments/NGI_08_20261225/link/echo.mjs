// Wrong-but-plausible messages from cyclic slot errors. Evaluation only.
import {encode,decode,send,ack} from './radio.mjs'
import {make,advance,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const n=625
const rotations=Array.from({length:n},(_,j)=>{
 const d=encode(j)
 return d.map((_,i)=>{
   const r=[...d.slice(i),...d.slice(0,i)]
   const y=decode(r.map(t=>[4,8,12,16,21][t]))
   assert(Number.isInteger(y))
   return {y,clean:encode(y).every((v,k)=>v===r[k])}
 })
})
function count(a,b,strict=false){
 const echo=j=>(a*j+b)%n
 const result={a,b,strict,agreed:0,wrong:0,wrongSameOffset:0,wrongReversingSense:0}
 for(let j=0;j<n;j++)for(let i=0;i<6;i++){
   const first=rotations[j][i]
   if(strict&&!first.clean)continue
   const y=first.y
   for(let q=0;q<6;q++){
     const back=rotations[echo(y)][q]
     if(strict&&!back.clean)continue
     if(back.y===echo(j)){
       result.agreed++
       if(y!==j){
         result.wrong++
         result.wrongSameOffset+=+(i===q)
         result.wrongReversingSense+=+(y%2!==j%2)
         result.first??={j,y,i,q}
       }
     }
   }
 }
 return result
}
// For a fixed d, which payloads could the receiver hear under ANY
// cyclic misregistration? Test disjointness over all offset pairs.
const conflicts=[]
const bad=new Uint8Array(n*n)
for(let j=0;j<n;j++)for(const {y} of rotations[j])if(j!==y){
 conflicts.push([j,y]);bad[j*n+y]=1
}
function find(){
 for(let a=1;a<n;a++)if(a%5!==0){
  next:for(let b=0;b<n;b++){
   for(const [j,y] of conflicts)if(bad[((a*y+b)%n)*n+(a*j+b)%n])continue next
   return [a,b]
  }
 }
 return null
}
const candidate=find()
console.log(candidate)
const checks=[[1,0,false],[1,0,true],[1,1,true],[1,1,false],[1,116,false]]
if(candidate)checks.push([...candidate,false])
const stats=checks.map(args=>count(...args))
const observations=[]
for(const [a,b,opts] of [[1,0,{shift:3}],[1,1,{shift:3}],[1,0,{shift:3,sync:true,window:32}]]) {
 const [from,to]=startRows(809708,2).map(r=>{
   const p=make('fixed',r,.7);advance(p,4096);return p.pair
 })
 const j=66,echo=j=>(a*j+b)%n
 const forward=send(from,to,j,opts)
 const returned=send(to,from,echo(forward.word),opts)
 const acknowledgment=ack(from,to,returned.word===echo(j))
 observations.push({j,a,b,opts,forward,returned,acknowledgment})
}
const [failure,plusOne,marked]=observations
assert(failure.forward.word===195&&failure.returned.word===66&&failure.acknowledgment.word===1)
assert(plusOne.acknowledgment.word===0)
assert(marked.forward.word===66&&marked.acknowledgment.word===1)
console.log(stats)
writeFileSync('echo.json',JSON.stringify({stats,observations},null,2)+'\n')
