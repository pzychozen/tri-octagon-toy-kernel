// Independent geometry and placement checks, no training data or server.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {makeLayer,newStack,readStack,layerFrame,layerSpan,layerMax,makeGrid,gridDefault,projectionSites,inPlane} from '../web/return-draw.js'
import {gaps,path,R,r} from '../web/return-flow.js'
const {shell}=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const mesh={vertices:shell}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const near=(a,b)=>assert(Math.abs(a-b)<1e-10,a+' ≠ '+b)
const same=(a,b)=>a.forEach((u,i)=>near(u,b[i]))
const values=JSON.stringify(newStack())
assert.deepEqual(readStack(values),newStack())
for(const change of [
  {turn:0.5},{tilt:null},{x:'0'},{scale:0},{scale:9},{offset:-5010},{id:0},{id:1},
  {color:'invalid'},{visible:'no'},{name:'   '},{torus:false,kernel:false}
]){
  const value=newStack();Object.assign(value.layers[0],change)
  assert.throws(()=>readStack(JSON.stringify(value)))
}
for(const layers of [null,[],Array.from({length:layerMax+1},(_,i)=>makeLayer(i+1))]){
  assert.throws(()=>readStack(JSON.stringify({version:1,layers})))
}
const one=makeLayer(1)
same(layerSpan(one,mesh),[-.5,.5])
same(layerSpan({...one,kernel:false},mesh),[-r,r])
same(layerSpan({...one,tilt:90},mesh),[-R-r,R+r])
same(layerFrame({...one,spin:1},3,12).place([1,0,0]),[0,1,0])
same(layerFrame({...one,spin:-1},3,12).place([1,0,0]),[0,-1,0])
same(layerFrame({...one,turn:90,tilt:90,roll:90}).place([0,1,0]),[0,1,0])
let total=0
for(const tick of [0,7.5,19,4999])for(const spin of [-1,.25,0,1.5])
for(const tilt of [-90,-25,0,85,123])for(const roll of [0,32,146]){
  const l=makeLayer(1,{x:2,y:-3,z:1.65,turn:24,tilt,roll,spin,scale:1.37})
  const {rows,place}=layerFrame(l,tick,12)
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)near(dot(rows[i],rows[j]),+(i===j))
  const [a,b,c]=rows
  near(dot(c,[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]),1)
  const [lo,hi]=layerSpan(l,mesh)
  const heights=shell.map(p=>place(p)[2]-l.z)
  same(layerSpan({...l,torus:false},mesh),[Math.min(...heights),Math.max(...heights)])
  const worldCenter=(side,num)=>[0,1,2].map(k=>gaps[side>0?0:1][num].reduce((sum,i)=>sum+place(shell[i])[k]/3,0))
  for(const side of [-1,1])for(let j=0;j<3;j++){
    const launch={side,j,spin:-1}
    same(place(path(launch,0)),worldCenter(side,j))
    same(place(path(launch,1)),worldCenter(-side,(j+2)%3))
    for(let i=0;i<=64;i++){
      const z=place(path(launch,i/64))[2]-l.z
      assert(z>=lo-1e-10&&z<=hi+1e-10)
    }
    total++
  }
}
console.log('Passed stack data round trips and validation, transforms, bounds and',total,'placed return paths.')


const grid=makeGrid()
assert.deepEqual(readStack(JSON.stringify(grid)),grid)
assert.equal(grid.layers.length,27)
assert.equal(new Set(grid.layers.map(q=>[q.x,q.y,q.z].join('/'))).size,27)
for(const axis of ['x','y','z']){
 const v=grid.layers.map(q=>q[axis])
 near(Math.max(...v),axis==='z'?1.11:2.14)
 near(v.reduce((a,b)=>a+b,0),0)
 assert.equal(grid.layers.filter(q=>inPlane(q,{axis,value:0})).length,9)
}
const view=(x,y,z)=>grid.layers.map(l=>({l,x:l[x],y:l[y],z:l[z]}))
for(const layout of [view('x','y','z'),view('x','z','y'),view('y','z','x')]){
 const sites=projectionSites(layout,1,true)
 assert.equal(sites.length,9)
 assert(sites.some(q=>q.l.id===1))
 assert.equal(projectionSites(layout,1,false).length,27)
}
grid.layers.find(q=>q.id===1).offset=2
assert.equal(projectionSites(view('x','z','y'),1,true).length,10)
const spaced=makeGrid({...gridDefault,xy:2.75,dz:1.9},grid)
assert.equal(spaced.layers.find(q=>q.id===1).offset,2)
assert.equal(grid.layers.find(q=>q.id===1).x,2.14)
const six=makeGrid({...gridDefault,nx:2,ny:1})
assert.deepEqual(six.layers.filter(q=>q.x>0).map(q=>q.id),[3,2,1])
assert.deepEqual(six.layers.filter(q=>q.x<0).map(q=>q.id),[5,4,6])
assert(six.layers.every(q=>q.y===0&&q.torus&&q.kernel))
for(const options of [{nx:4},{ny:0},{nz:1.1},{xy:-1},{dz:0},{xy:Infinity},{dz:NaN}]){
 assert.throws(()=>makeGrid({...gridDefault,...options}))
}
assert.throws(()=>readStack(JSON.stringify({...grid,layers:six.layers})))
console.log('Passed lattice, projection, slice and pre-grid compatibility checks.')
