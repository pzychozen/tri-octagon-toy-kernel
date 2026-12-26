// Independent check of the guide's counting filter and the premise it needs.
import assert from 'node:assert/strict'
import {G} from '../NGI_12_20261226/common.mjs'
import {csv,list} from './cells.mjs'
const choose=(n,k)=>k===0?1:choose(n-1,k-1)*n/k
const results=[]
for(const n of [12,13]){
 const values=new Map()
 for(const k of [2,3,6]){
  const weights=[choose(n-2,k-1),choose(n-2,k)+choose(n-2,k-2),choose(n-2,k-1)]
  assert.equal(weights.reduce((a,b)=>a+b),choose(n,k))
  for(let i=0;i<3;i++){
    const p=18+18*(i-1)/k
    values.set(p,(values.get(p)||0)+weights[i])
  }
 }
 const sorted=[...values].sort(([i],[j])=>i-j)
 console.log(n,sorted)
 assert.deepEqual(sorted.map(([i])=>i),[9,12,15,18,21,24,27])
 assert.deepEqual(sorted.map(([,v])=>v),n===13?[11,55,462,1024,462,55,11]:[10,45,252,596,252,45,10])
}
// If every remaining point lands at midpoint then every rank-k barycenter
// with just one endpoint gives one of the six off-center hits, as in the guide.
const sites=[9,12,15,21,24,27]
for(const scale of [.78,.84,.885,.99])for(const degrees of list(360,i=>i)){
 const p=G.sites(degrees,scale)
 let best=0,perfect=0,which='',gold=0
 for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
  const r=G.sub(p[j],p[i]),d=G.dot(r,r)
  let central=0
  for(let k=0;k<p.length;k++)if(k!==i&&k!==j){
    const pos=36*G.dot(G.sub(p[k],p[i]),r)/d
    if(Math.abs(pos-18)<1e-8)central++
    if(sites.some(s=>Math.abs(s-pos)<1e-8))gold++
  }
  if(central>best){best=central;which=i+'-'+j}
  if(central===35)perfect++
 }
 results.push({scale,degrees,best,which,perfect,gold})
}
console.log('Largest midpoint count',Math.max(...results.map(x=>x.best)),'perfect pairs',results.reduce((acc,x)=>acc+x.perfect,0))
csv('projection',results)
