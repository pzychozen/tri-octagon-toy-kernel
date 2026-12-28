// Centered static meshes in Research 043 cube coordinates. The renderer supplies
// the shell frame and scale. All five primary circumradii are one.
import {I, V, parity, add, mul, rad} from './cube-math.js'

const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const sub=(a,b)=>add(a,mul(b,-1))
const cross=([x,y,z],[u,v,w])=>[y*w-z*v,z*u-x*w,x*v-y*u]
const unit=v=>mul(v,1/Math.hypot(...v))
const mean=(points,ids)=>mul(ids.map(i=>points[i]).reduce(add),1/ids.length)
const eps=1e-10

// Sort around a face normal pointing away from the origin. The centroid is
// parallel to the normal for these regular faces on a centered sphere.
function outward(points,ids){
  const c=mean(points,ids)
  const u=unit(sub(points[ids[0]],c)), v=cross(unit(c),u)
  const angle=i=>Math.atan2(dot(points[i],v),dot(points[i],u))
  return ids.sort((a,b)=>angle(a)-angle(b))
}

// Only the tetrahedron, cube and icosahedron need a hull. A supporting plane
// collects every coplanar vertex, so a square never acquires a diagonal.
function hull(points){
  const faces=new Map()
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++)for(let k=j+1;k<points.length;k++){
    const n=unit(cross(sub(points[j],points[i]),sub(points[k],points[i])))
    const side=points.map(p=>dot(n,sub(p,points[i])))
    if(Math.min(...side)<-eps && Math.max(...side)>eps)continue
    const ids=side.flatMap((x,index)=>Math.abs(x)<eps?[index]:[])
    faces.set(ids.join(','),ids)
  }
  return Array.from(faces.values(),ids=>outward(points,ids))
}

function mesh(vertices,faces,dual){
  // Index centers by face. Each primary edge separates two faces, and their
  // centers form its corresponding edge on the inscribed dual.
  const dualVertices=faces.map(f=>mean(vertices,f))
  const edgeFaces=new Map()
  faces.forEach((f,i)=>f.forEach((a,j)=>{
    const b=f[(j+1)%f.length]
    const key=Math.min(a,b)+','+Math.max(a,b)
    if(!edgeFaces.has(key))edgeFaces.set(key,[])
    edgeFaces.get(key).push(i)
  }))
  const edges=Array.from(edgeFaces.keys(),s=>s.split(',').map(Number))
  const dualEdges=Array.from(edgeFaces.values())
  const dualFaces=vertices.map((_,i)=>outward(dualVertices,faces.flatMap((f,j)=>f.includes(i)?[j]:[])))
  const [a,b]=edges[0], [u,v]=dualEdges[0]
  const edgeLength=Math.hypot(...sub(vertices[a],vertices[b]))
  const inradius=Math.hypot(...dualVertices[0])
  const dihedral=Math.acos(-dot(unit(dualVertices[u]),unit(dualVertices[v])))/rad
  return {vertices,edges,faces,dual,dualVertices,dualEdges,dualFaces,edgeLength,inradius,dihedral}
}

function seed(points,dual){
  const vertices=points.map(unit)
  return mesh(vertices,hull(vertices),dual)
}
const fromDual=(s,name)=>mesh(s.dualVertices.map(unit),s.dualFaces,name)
const corners=V.map(v=>I.map(j=>1-2*((v>>j)&1)))
const phi=(1+Math.sqrt(5))/2
const golden=[]
for(const a of [-1,1])for(const b of [-phi,phi])golden.push([0,a,b],[b,0,a],[a,b,0])

const tetrahedron=seed(corners.filter((_,i)=>parity(i)===1),'tetrahedron')
const cube=seed(corners,'octahedron')
const octahedron=fromDual(cube,'cube')
const icosahedron=seed(golden,'dodecahedron')
const dodecahedron=fromDual(icosahedron,'icosahedron')
export const solids={tetrahedron,cube,octahedron,icosahedron,dodecahedron}
