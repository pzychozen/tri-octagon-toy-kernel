// Run with node tests/solids-math.mjs. No server or simulation run required.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {frame, turn, parity, wires, tetra} from '../web/cube-math.js'
import {solids} from '../web/solids-math.js'

const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const {basis}=frame({vertices:ref.shell,faces:ref.faces})
const world=p=>basis.map((_,j)=>p.reduce((s,x,i)=>s+x*basis[i][j],0))
const diff=(a,b)=>a.map((x,i)=>x-b[i])
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const norm=v=>Math.hypot(...v)
const dist=(a,b)=>norm(diff(a,b))
const unit=a=>a.map(x=>x/norm(a))
const near=(a,b)=>assert(Math.abs(a-b)<1e-12,a+' vs '+b)
const same=(a,b)=>near(dist(a,b),0)
const has=(points,v)=>assert.equal(points.filter(p=>dist(p,v)<1e-12).length,1)
const key=([i,j])=>i<j?i+','+j:j+','+i
const edgeSet=edges=>new Set(edges.map(key))
const det=([x,y,z],[a,b,c],[i,j,k])=>x*(b*k-c*j)-y*(a*k-c*i)+z*(a*j-b*i)
const centroid=pts=>pts[0].map((_,j)=>pts.reduce((s,p)=>s+p[j],0)/pts.length)

const {sqrt}=Math, phi=(1+sqrt(5))/2, goldenRadius=sqrt((5+2*sqrt(5))/15)
// Closed forms for circumradius 1, independent of the mesh construction.
// Columns: V, E, F, sides per face, valence, edge length, inradius, cosine of inner dihedral.
const expected={
  tetrahedron:[4,6,4,3,3,4/sqrt(6),1/3,1/3],
  cube:[8,12,6,4,3,2/sqrt(3),1/sqrt(3),0],
  octahedron:[6,12,8,3,4,sqrt(2),1/sqrt(3),-1/3],
  icosahedron:[12,30,20,3,5,2/sqrt(1+phi*phi),goldenRadius,-sqrt(5)/3],
  dodecahedron:[20,30,12,5,3,2/(sqrt(3)*phi),goldenRadius,-1/sqrt(5)]
}

function regular(vertices,edges,faces,[V,E,F,p,q,length,r,cosine]){
  assert.deepEqual([vertices.length,edges.length,faces.length],[V,E,F])
  assert.equal(V-E+F,2)
  same(centroid(vertices),[0,0,0])
  const links=edgeSet(edges),uses=new Set()
  assert.equal(links.size,E)
  vertices.forEach((a,i)=>{
    near(norm(a),1)
    assert.equal(edges.filter(e=>e.includes(i)).length,q)
    // On each of these regular solids, edges are exactly the closest pairs.
    for(let j=i+1;j<V;j++){
      const d=dist(a,vertices[j])
      if(links.has(key([i,j])))near(d,length)
      else assert(d>length+1e-8)
    }
  })
  const normals=faces.map(f=>{
    assert.equal(f.length,p)
    assert.equal(new Set(f).size,p)
    const c=centroid(f.map(i=>vertices[i])), n=unit(c)
    near(norm(c),r)
    vertices.forEach((a,i)=>{
      if(f.includes(i))near(dot(a,n),r)
      else assert(dot(a,n)<r-1e-8)
    })
    f.forEach((i,k)=>{
      const j=f[(k+1)%p],u=unit(diff(vertices[i],c)),v=unit(diff(vertices[j],c))
      assert(links.has(key([i,j])))
      assert(!uses.has(i+','+j))
      uses.add(i+','+j)
      near(dot(u,v),Math.cos(2*Math.PI/p))
      near(det(u,v,n),Math.sin(2*Math.PI/p))
    })
    return n
  })
  for(const [i,j] of edges){
    assert(uses.has(i+','+j) && uses.has(j+','+i))
    const adjacent=normals.filter((_,f)=>faces[f].includes(i)&&faces[f].includes(j))
    assert.equal(adjacent.length,2)
    near(dot(...adjacent),-cosine)
  }
}

assert.deepEqual(Object.keys(solids).sort(),Object.keys(expected).sort())
for(const [name,s] of Object.entries(solids)){
  regular(s.vertices,s.edges,s.faces,expected[name])
  near(s.edgeLength,expected[name][5])
  near(s.inradius,expected[name][6])
  near(Math.cos(s.dihedral*Math.PI/180),expected[name][7])
  assert.equal(solids[s.dual].dual,name)
  const dual=s.dualVertices.map(unit)
  regular(dual,s.dualEdges,s.dualFaces,expected[s.dual])
  s.faces.forEach((f,i)=>{
    same(centroid(f.map(j=>s.vertices[j])),s.dualVertices[i])
    // The tetrahedron's dual uses the complementary four cube corners.
    has(solids[s.dual].vertices,name==='tetrahedron'?dual[i].map(x=>-x):dual[i])
  })
  s.edges.forEach(([a,b],i)=>{
    const [u,v]=s.dualEdges[i]
    assert([u,v].every(f=>s.faces[f].includes(a)&&s.faces[f].includes(b)))
    near(dot(diff(s.vertices[a],s.vertices[b]),diff(dual[u],dual[v])),0)
    same(unit(centroid([s.vertices[a],s.vertices[b]])),unit(centroid([dual[u],dual[v]])))
  })
  s.dualFaces.forEach((f,i)=>same(unit(centroid(f.map(j=>dual[j]))),s.vertices[i]))
  const pts=s.vertices.map(world)
  for(const p of pts)has(pts,turn(p,120))
}
const {cube,tetrahedron,dodecahedron}=solids
assert.deepEqual(edgeSet(cube.edges),edgeSet(wires))
const both=[]
cube.vertices.forEach((v,i)=>{
  same(world(v),ref.Q[i])
  has(dodecahedron.vertices,v)
  has(parity(i)===1?tetrahedron.vertices:tetrahedron.dualVertices.map(unit),v)
})
for(const tet of [tetrahedron.vertices,tetrahedron.dualVertices.map(unit)]){
  const ids=tet.map(v=>cube.vertices.findIndex(p=>dist(p,v)<1e-12))
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)both.push([ids[i],ids[j]])
}
assert.deepEqual(edgeSet(both),edgeSet(tetra))
console.log('Five regular solids and duals, outward faces, dihedrals, cube labels and 120-degree shell symmetry passed.')
