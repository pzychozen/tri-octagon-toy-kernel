// Learn ONLY from the 64 original layouts. For each initial observation,
// the external teacher has assessed separate runs of trust and confirmation.
// A hold is worth zero. Freeze before testing any decision policy on fresh.
import {readFileSync,writeFileSync} from 'node:fs'
import {choose} from './choice.mjs'
import assert from 'node:assert/strict'
const root=process.env.NGI_OUT||'evidence'
const csv=path=>{
 const [hdr,...rows]=readFileSync(path,'utf8').trim().split(/\r?\n/).map(s=>s.split(','))
 return rows.map(r=>Object.fromEntries(hdr.map((k,i)=>[k,r[i]])))
}
const points={}
for(let b=0;b<4;b++){
 const get=a=>csv(root+'/original/train'+a+b+'.csv')
 const ask=get('Ask'),trust=get('Trust')
 for(const [i,x] of trust.entries()){
   const y=ask[i],key=x.key
   assert.equal(key,y.key);assert.equal(x.heard,y.heard)
   if(key==='none')continue
   const p=points[key]??={n:0,x:0,y:0,t:0,a:0}
   // Three equally spaced action axes. Dot products recover value
   // differences up to common centering and a positive scale.
   p.x+= +x.score-.5*y.score
   p.y+= Math.sqrt(.75)*y.score
   p.t+=+x.score;p.a+=+y.score;p.n++
 }
}
const weights={vector:{},scalar:{}},samples=[]
for(const key of Object.keys(points).sort()){
  const {x,y,t,a,n}=points[key]
  weights.vector[key]=[x/n,y/n]
  weights.scalar[key]=[t/n,a/n]
  const action=choose('vector',key,weights.vector)
  assert.equal(choose('scalar',key,weights.scalar),action)
  samples.push({key,n,trust:t/n,ask:a/n,action})
}
writeFileSync(root+'/model.json',JSON.stringify({weights,samples},null,2)+'\n')
console.table(samples)
