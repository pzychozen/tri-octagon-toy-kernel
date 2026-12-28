// Static geometry. Coordinates use the centered, unit-width shell from the Lab.
import {frame, add, mul, turn, rad, finiteMargin} from './cube-math.js'
import {solids} from './solids-math.js'
import {setup} from './scene.js'

const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const unit=v=>mul(v,1/Math.hypot(...v))
export const colors={tetrahedron:'#ff9975',cube:'#79dfbb',octahedron:'#80ccff',icosahedron:'#94a4ff',dodecahedron:'#e6a3ee'}

// Size the sphere first. A plane contact is marked only if it lies on the finite octagon.
export function placement(mesh,key,degrees,fit){
  const model=solids[key], F=frame(mesh)
  const axes=F.basis.map(v=>turn(v,degrees))
  const rotate=v=>axes.map((u,i)=>mul(u,v[i])).reduce(add)
  const points=model.vertices.map(rotate)
  const support=Math.max(...F.panels.flatMap(p=>points.map(v=>dot(v,p.n))))
  const tipRadius=Math.hypot(...mesh.vertices[0])
  const radius={sphere:F.d,contact:F.d/support,tips:tipRadius}[fit]
  const project=v=>mul(rotate(v),radius)
  const vertices=points.map(v=>mul(v,radius))
  const touches=F.panels.map(p=>vertices.flatMap((v,i)=>
    Math.abs(dot(v,p.n)-p.dist)<1e-9 && finiteMargin(p,v)>-1e-9 ? [i] : []))
  return {model,vertices,radius,tipRadius,project,touches,centers:model.dualVertices.map(project)}
}

const goldenLoops=[0,1,2].map(j=>[0,1,3,2].map(i=>3*i+j))
function guides(key,project){
  const {vertices,edges}=solids.cube
  const box=vertices.map(v=>project(mul(v,key==='octahedron'?Math.sqrt(3):1)))
  const tetra=solids.tetrahedron
  if(key==='icosahedron'){
    return goldenLoops.map((loop,i)=>({
      vertices:loop.map(j=>project(solids.icosahedron.vertices[j])),
      edges:[[0,1],[1,2],[2,3],[3,0]],color:['#ffb372','#5be2cd','#ff8cab'][i]
    }))
  }
  const lines=key==='cube'?[]:[{vertices:box,edges,color:'#8eb5df'}]
  if(key==='cube'||key==='tetrahedron'){
    lines.push({vertices:tetra.vertices.map(v=>project(mul(v,-1))),edges:tetra.edges,color:'#ffb372'})
    if(key==='cube')lines.push({vertices:tetra.vertices.map(project),edges:tetra.edges,color:'#b9a2ff'})
  }
  return lines
}

function camera(az,el){
  const a=az*rad,b=el*rad,sa=Math.sin(a),ca=Math.cos(a),sb=Math.sin(b),cb=Math.cos(b)
  const x=[ca,sa,0],y=[-sa*sb,ca*sb,cb],eye=[sa*cb,-ca*cb,sb]
  return {eye,xy:v=>[dot(x,v),-dot(y,v)]}
}

// Draw the exact mesh on each selector, with subdued back edges.
export function icon(model){
  const {eye,xy}=model===solids.tetrahedron?camera(126,23):camera(31,22)
  const pts=model.vertices.map(p=>xy(p).map(v=>(32+27*v).toFixed(2)))
  const front=model.dualVertices.map(c=>dot(c,eye)>0)
  const edges=model.edges.map(([i,j],k)=>{
    const on=model.dualEdges[k].some(f=>front[f])
    return '<path d="M'+pts[i]+'L'+pts[j]+'" opacity="'+(on?1:.35)+'"/>'
  })
  return '<svg viewBox="0 0 64 64" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.65" stroke-linecap="round">'+edges.join('')+'</svg>'
}

export function paint(canvas,mesh,state,scene){
  const {c,w,h}=setup(canvas)
  if(!w||!h)return ()=>-1
  const {key,az,el,face,mode,shell,zoom,fill}=state
  const {vertices,model,centers,project,radius,tipRadius,touches}=scene
  const guides3d=mode==='build'?guides(key,project):[]
  const size=Math.max(radius,shell?tipRadius:0,...guides3d.flatMap(g=>g.vertices.map(p=>Math.hypot(...p))))
  const scale=Math.min(w,h)*.422*zoom/size
  const {eye,xy}=camera(az,el)
  function pos(v){
    const [a,b]=xy(v)
    return [w/2+a*scale,h/2+b*scale]
  }
  function path(points,closed=false){
    const p=new Path2D()
    points.forEach((v,i)=>i?p.lineTo(...pos(v)):p.moveTo(...pos(v)))
    if(closed)p.closePath()
    return p
  }
  function stroke(points,color,width,closed=false){
    c.lineWidth=width;c.strokeStyle=color;c.stroke(path(points,closed))
  }
  function node(v,color,r){
    c.beginPath();c.arc(...pos(v),r,0,2*Math.PI);c.fillStyle=color;c.fill()
  }
  c.lineJoin='round';c.lineCap='round'
  const tint=colors[key]
  if(shell){
    for(const f of mesh.faces){
      const polygon=f.map(i=>mesh.vertices[i])
      c.fillStyle='#8fc8fa08';c.fill(path(polygon,true))
      stroke(polygon,'#93b7e57a',1.1,true)
    }
  }
  const light=centers.map(v=>dot(unit(v),eye))
  const fronts=model.faces.flatMap((f,i)=>light[i]>1e-9?[i]:[])
  const surface=model.faces.map(f=>path(f.map(k=>vertices[k]),true))
  const visible=model.edges.map((_,k)=>model.dualEdges[k].some(i=>light[i]>1e-9))
  const highlight=mode==='dual'
  for(const i of fronts){
    if(!fill&&(!highlight||i!==face))continue
    c.globalAlpha=highlight&&i===face ? .24 : .038+.075*light[i]
    c.fillStyle=highlight&&i===face?'#ffbd73':tint
    c.fill(surface[i])
  }
  c.globalAlpha=1
  function wires(points,edges,color,width){
    for(const [a,b] of edges)stroke([points[a],points[b]],color,width)
  }
  wires(vertices,model.edges.filter((_,i)=>!visible[i]),tint+'72',1.25)
  if(highlight){
    wires(centers,model.dualEdges,'#ffc477cf',1.55)
    for(const v of centers)node(v,'#ffbd74',2.9)
    c.setLineDash([4,5]);stroke([[0,0,0],centers[face]],'#ffd89e',1.4);c.setLineDash([])
    node([0,0,0],'#ffffffe3',2.4)
  }
  wires(vertices,model.edges.filter((_,i)=>visible[i]),tint,2)
  for(const g of guides3d){
    wires(g.vertices,g.edges,g.color,2)
    g.vertices.forEach(v=>node(v,g.color,3.1))
  }
  for(const v of vertices){node(v,tint+'33',6);node(v,tint,3);node(v,'#ffffff',1.55)}
  if(highlight){
    c.strokeStyle='#ffe2aa';c.lineWidth=2.6;c.stroke(surface[face])
    node(centers[face],'#ffba5650',11);node(centers[face],'#ffb754',6);node(centers[face],'#fff6d6',3)
  }
  if(shell&&state.fit==='contact'){
    c.strokeStyle='#ff8db3';c.lineWidth=2
    for(const k of new Set(touches.flat())){
      c.beginPath();c.arc(...pos(vertices[k]),8,0,2*Math.PI);c.stroke()
    }
  }
  // Hit testing uses the same orthographic view as the face fills, in CSS pixels.
  return (x,y)=>{
    c.save();c.resetTransform()
    const index=fronts.find(i=>c.isPointInPath(surface[i],x,y))
    c.restore()
    return index??-1
  }
}
