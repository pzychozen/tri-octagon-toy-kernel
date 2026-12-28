// End-to-end static placement checks using the archived Research 043 panels.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {frame,geometry} from '../web/cube-math.js'
import {solids} from '../web/solids-math.js'
import {placement} from '../web/solids-scene.js'

const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const mesh={vertices:ref.shell,faces:ref.faces}
const {sqrt,PI}=Math, rad=PI/180, d=sqrt(3)/6, phi=(1+sqrt(5))/2
const sub=(a,b)=>a.map((x,i)=>x-b[i]), dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const norm=v=>Math.hypot(...v), unit=v=>v.map(x=>x/norm(v))
const cross=([a,b,c],[x,y,z])=>[b*z-c*y,c*x-a*z,a*y-b*x]
const center=pts=>pts[0].map((_,j)=>pts.reduce((s,p)=>s+p[j],0)/pts.length)
const near=(x,y)=>assert(Math.abs(x-y)<1e-11,x+' vs '+y)
const same=(a,b)=>near(norm(sub(a,b)),0)
const tip=Math.hypot(d,.5/Math.cos(PI/8))
for(const v of ref.shell)near(norm(v),tip)

// Independent plane normals and polygon containment from the archived edges.
// Projecting onto a panel's plane alone would include points beyond its rim.
const panels=ref.faces.map(ids=>{
  const p=ids.map(i=>ref.shell[i])
  const n=unit(cross(sub(p[1],p[0]),sub(p[2],p[0])))
  const offset=dot(n,p[0])
  near(Math.abs(offset),d)
  const sides=p.map((a,i)=>unit(cross(n,sub(p[(i+1)%p.length],a))))
  return {
    support:v=>dot(n,v)*Math.sign(offset),
    inside:v=>sides.every((u,i)=>dot(u,sub(v,p[i]))>=-1e-11)
  }
})
const F=frame(mesh)
function check(key,angle,fit){
  const s=placement(mesh,key,angle,fit)
  const {vertices:v,model,centers,radius,touches}=s
  assert.equal(model,solids[key])
  near(s.tipRadius,tip)
  same(center(v),[0,0,0])
  for(const a of v)near(norm(a),radius)
  for(const [a,b] of model.edges)near(norm(sub(v[a],v[b])),radius*model.edgeLength)
  model.faces.forEach((ids,j)=>{
    same(centers[j],center(ids.map(i=>v[i])))
    near(norm(centers[j]),model.inradius*radius)
  })
  if(fit==='sphere')near(radius,d)
  if(fit==='tips')near(radius,tip)
  for(const [j,p] of panels.entries()){
    const h=Math.max(...v.map(p.support))
    if(fit==='sphere')assert(h<=d+1e-11)
    if(fit==='contact')near(h,d)
    const finite=v.flatMap((a,i)=>Math.abs(p.support(a)-d)<1e-11&&p.inside(a)?[i]:[])
    assert.deepEqual(touches[j],finite)
    if(fit==='contact')assert(finite.length>0)
  }
  if(key==='cube'&&fit==='contact'){
    const original=geometry(F,'contact',.84,angle).layers[0]
    near(radius,original.r)
    v.forEach((p,i)=>same(p,original.points[i]))
    assert.deepEqual(touches,original.checks.map(q=>q.ids))
  }
  return s
}

// The common vertical axis cycles the three Cartesian axes. The point set
// returns after 120 degrees, although the vertex indices can be permuted.
for(const key of Object.keys(solids)){
  for(const fit of ['sphere','tips','contact']){
    for(const angle of [-75,0,7.5,15,30,60,90,119.9]){
      const s=check(key,angle,fit), t=check(key,angle+120,fit)
      near(s.radius,t.radius)
      for(const p of s.vertices)assert(t.vertices.some(q=>norm(sub(p,q))<1e-11))
    }
  }
  for(let a=0;a<=120;a++)check(key,a,'contact')
}

// At a change of supporting vertex, two corners share the same panel.
// This angle solves equal support for (φ,0,−1) and (1,−φ,0).
const delta=Math.atan(1/(sqrt(3)*phi**3))/rad
for(const [key,angles] of Object.entries({
  tetrahedron:[60],cube:[30,90],octahedron:[30,90],
  icosahedron:[delta,delta+60],dodecahedron:[delta,delta+30,delta+60,delta+90]
})){
  for(const angle of angles){
    const left=check(key,angle-.001,'contact'), tie=check(key,angle,'contact'), right=check(key,angle+.001,'contact')
    tie.touches.forEach((ids,j)=>{
      assert.equal(ids.length,2)
      assert(tie.model.edges.some(e=>e.every(i=>ids.includes(i))))
      assert.equal(left.touches[j].length,1)
      assert.equal(right.touches[j].length,1)
      assert.deepEqual([...left.touches[j],...right.touches[j]].sort((a,b)=>a-b),ids)
    })
  }
}
near(placement(mesh,'cube',30,'contact').radius,1/sqrt(8))
near(placement(mesh,'octahedron',30,'contact').radius,1/sqrt(6))
near(placement(mesh,'icosahedron',delta,'contact').radius,sqrt(phi+2)/(2*phi*sqrt(3)))
near(placement(mesh,'dodecahedron',delta,'contact').radius,1/(2*phi))

// Three distinct tetrahedron vertices each touch two adjacent panels.
const t=placement(mesh,'tetrahedron',60,'contact')
near(t.radius,sqrt(6)/4)
near(t.radius,2*placement(mesh,'tetrahedron',0,'contact').radius)
near(t.model.edgeLength*t.radius,1)
assert.equal(new Set(t.touches.flat()).size,3)
for(let i=0;i<3;i++){
  const j=(i+1)%3
  const seam=ref.faces[i].filter(id=>ref.faces[j].includes(id)).map(id=>ref.shell[id])
  assert.equal(seam.length,2)
  const v=t.vertices[t.touches[i].find(k=>t.touches[j].includes(k))]
  for(const p of seam)near(Math.hypot(p[0]-v[0],p[1]-v[1]),0)
  near(v[2],-1/(2*sqrt(6)))
  near(v[2]-Math.min(...seam.map(p=>p[2])),(sqrt(2)-1)/2-1/(2*sqrt(6)))
}
console.log('All five shell placements, three scales, 120-degree symmetry and finite panel contacts passed.')
