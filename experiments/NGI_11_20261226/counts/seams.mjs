// Independent mesh-only check of a post-hoc partition. No BV data are used.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const data=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const root='../../../'
const {shell,faces}=JSON.parse(data(root+'notebook/043_Monster_Cube/geometry.json'))
const range=n=>Array.from({length:n},(_,i)=>i)
const count=new Map()
for(const f of faces)for(let i=0;i<f.length;i++){
 const key=[f[i],f[(i+1)%f.length]].sort((a,b)=>a-b).join(',')
 count.set(key,(count.get(key)||0)+1)
}
const graph=range(shell.length).map(()=>[])
const seams=[]
for(const [key,n] of count){
 const [i,j]=key.split(',').map(Number)
 graph[i].push(j);graph[j].push(i)
 if(n===2)seams.push([i,j])
}
assert.equal(seams.length,3)
const sectors=seams.map(([i,j])=>[...new Set([i,j,...graph[i],...graph[j]])].sort((a,b)=>a-b))
assert.deepEqual(sectors.map(a=>a.length),[6,6,6])
assert.deepEqual(sectors.flat().sort((a,b)=>a-b),range(18))
const group=i=>sectors.findIndex(g=>g.includes(i%18))
const census=[0,0,0,0]
for(let i=0;i<37;i++)for(let j=0;j<i;j++){
 census[i===36?0:i<18||j>=18?1:group(i)===group(j)?2:3]++
}
assert.deepEqual(census,[36,306,108,216])
assert.equal(census.reduce((a,b)=>a+b),666)
// Independent check of incidence, from actual Lean face lists.
const body=data(root+'lean/TriOctagon/OuterData.lean').split('def listA :')[1].split('def facesA')[0]
const triangles=Array.from(body.matchAll(/,\[(\d+),(\d+),(\d+)\]\)/g),m=>m.slice(1).map(Number))
const sides=new Map()
for(const t of triangles)for(let i=0;i<3;i++){
 const key=t.filter((_,k)=>i!==k).sort((a,b)=>a-b).join(',')
 sides.set(key,(sides.get(key)||0)+1)
}
assert.equal(triangles.length,32);assert.equal(sides.size,48)
assert([...sides.values()].every(v=>v===2))
assert.equal(new Set(triangles.flat()).size,18)
const samples=m=>18+48*(m-2)+32*(m-2)*(m-3)/2
for(const m of [32,33,37])assert.equal(samples(m),2+16*(m-1)**2)
const val=Math.PI*Math.E*(1+Math.sqrt(5))/2,est=3+34/Math.PI
console.log({seams,sectors,census,markedFraction:census[3]/666,sitesOnHull37:samples(37),val,est,relativePercent:100*(est-val)/val})
