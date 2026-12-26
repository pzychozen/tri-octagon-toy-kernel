// Node 24, no packages. Run from this directory or use the absolute path.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const html=read('Simplex.html')
const source=JSON.parse(read('../../../notebook/043_Monster_Cube/geometry.json'))
const mesh=JSON.parse(html.match(/^const mesh=(.+)$/m)[1])
const {shell,faces}=mesh
assert.deepEqual(mesh,{shell:source.shell,faces:source.faces})
assert.equal(shell.length,18)
assert.equal(faces.length,3)
const near=(x,y)=>Math.abs(x-y)<1e-10
const add=(a,b,t=1)=>a.map((x,i)=>x+t*b[i])
const mul=(a,m)=>a.map(x=>x*m)
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0)
const cross=(a,b)=>a.map((_,i)=>a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])
const key=(a,b)=>[Math.min(a,b),Math.max(a,b)].join(',')
const C=mul(shell.reduce((u,v)=>add(u,v)),1/18)
assert(C.every(x=>near(x,0)))
const sites=[C,...shell,...shell.map(v=>add(C,mul(add(v,C,-1),.84)))]
assert.equal(sites.length,37)
const seams=new Set()
for(const f of faces){
  assert.equal(new Set(f).size,8)
  f.forEach((v,i)=>seams.add(key(v,f[(i+1)%8])))
}
assert.equal(seams.size,21)
const groups=[0,0,0],pairs=new Set()
for(let j=1;j<37;j++)for(let i=0;i<j;i++){
 const d=add(sites[i],sites[j],-1)
 assert(dot(d,d)>1e-10)
 pairs.add(key(i,j))
 groups[!i?2:i<=18&&j>18?1:0]++
}
assert.deepEqual(groups,[306,324,36]);assert.equal(pairs.size,666)
console.log('Nested shell sites',sites.length,'panel edges',2*seams.size,'pair classes',groups,'total',pairs.size)
for(const side of [37,33,32]){
 const vertices=13,edges=vertices*(vertices-1)/2,triples=vertices*(vertices-1)*(vertices-2)/6
 const lattice=new Set()
 // Integer barycentric coordinates. A shared-edge point has zero third weight.
 for(let k=2;k<vertices;k++)for(let t=0;t<side;t++)for(let i=0;i<side-t;i++){
   const p=Array(vertices).fill(0);p[0]=i;p[1]=side-t-1-i;p[k]=t;lattice.add(p.join(','))
 }
 const extra=side*(side-1)/2
 assert.equal(lattice.size,side+(vertices-2)*extra)
 console.log({side,vertices,edges,triples,common:vertices-2,extra,union:lattice.size})
}
// Independent numerical cross-check of extension A (width 1 and t=1/2).
const A=[]
for(const e of seams){
 const [a,b]=e.split(',').map(i=>shell[i])
 const m=mul(add(a,b),.5),d=add(b,a,-1)
 assert(near(Math.sqrt(dot(d,d)),Math.SQRT2-1))
 for(const s of [-1,1]){
   const p=add(m,d,.5*s/Math.sqrt(dot(d,d)))
   if(A.every(q=>Math.hypot(...add(p,q,-1))>1e-9))A.push(p)
 }
}
assert.equal(A.length,18)
assert(A.every(p=>shell.every(v=>Math.hypot(...add(p,v,-1))>1e-9)))
const hullEdges=new Set()
let triangles=0
for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
 const n=cross(add(A[j],A[i],-1),add(A[k],A[i],-1))
 assert(dot(n,n)>1e-12)
 const dr=A.map(v=>dot(n,add(v,A[i],-1)))
 if(Math.min(...dr)<-1e-9&&Math.max(...dr)>1e-9)continue
 assert.equal(dr.filter(d=>Math.abs(d)<1e-9).length,3)
 triangles++
 for(const [a,b] of [[i,j],[j,k],[k,i]])hullEdges.add(key(a,b))
}
assert.equal(triangles,32);assert.equal(hullEdges.size,48)
console.log('A: original + extension points',shell.length+A.length,'hull V/E/F',[A.length,hullEdges.size,triangles])
