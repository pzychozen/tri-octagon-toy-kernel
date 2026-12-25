// Research 043 • static folded mesh and independently labelled spherical attachment.
// All points here are in the shell frame. A common world turn belongs to the renderer.
export const I=[0,1,2], V=[0,1,2,3,4,5,6,7], rad=Math.PI/180
const sign=(v,j)=>1-2*((v>>j)&1), tol=1e-10
export const parity=v=>sign(v,0)*sign(v,1)*sign(v,2)
export const add=(a,b)=>a.map((x,i)=>x+b[i]), mul=(a,s)=>a.map(x=>x*s)
const sub=(a,b)=>add(a,mul(b,-1)), dot=(a,b)=>a.reduce((n,x,i)=>n+x*b[i],0)
const unit=a=>mul(a,1/Math.hypot(...a))
const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a]
export function turn([x,y,z],deg){
  const a=rad*deg,c=Math.cos(a),s=Math.sin(a)
  return [c*x-s*y,s*x+c*y,z]
}
const pairs=V.flatMap(a=>V.filter(b=>a<b).map(b=>[a,b]))
export const wires=pairs.filter(([a,b])=>[1,2,4].includes(a^b))
export const tetra=pairs.filter(([a,b])=>parity(a)===parity(b))
const P=V.map(v=>I.map(j=>sign(v,j)))
const gray=V.map(k=>k^(k>>1))
export const flags=I.flatMap(j=>V.map(v=>{
  const d=I.find(i=>i!==j && sign(v,j)*cross(P[v],P[v^(1<<i)])[j]>0)
  const k=3-j-d, end=v^(1<<d), slot=gray.indexOf(v)
  return {id:8*j+v,j,v,end,rev:8*k+end,k,slot,angle:(120*j+45*slot)%360}
}))
export const links=flags.filter(f=>f.id<f.rev).map(f=>[f.id,f.rev])
export const triangles=V.flatMap(v=>I.map(j=>[8*j+v,8*((j+1)%3)+v]))
export function frame({vertices,faces}){
  const panels=faces.map(ids=>{
    const pts=ids.map(i=>vertices[i])
    const center=mul(pts.reduce(add),1/pts.length), n=unit(center)
    // Orient each in-plane half-space toward the panel interior, independent of winding.
    const sides=pts.map((a,i)=>{
      const b=pts[(i+1)%pts.length], q=unit(cross(n,sub(b,a)))
      const inward=mul(q,Math.sign(dot(q,sub(center,a))))
      return {inward,offset:dot(inward,a)}
    })
    return {pts,n,sides,dist:dot(n,center)}
  })
  const basis=panels.map(({n})=>add(mul(n,Math.sqrt(2/3)),[0,0,1/Math.sqrt(3)]))
  if(panels.length!==3 || panels.some(p=>p.sides.length!==8||Math.abs(p.dist-Math.sqrt(3)/6)>tol)
      || Math.abs(dot(cross(...basis),basis[2])-1)>tol)throw Error('Unexpected shell width or panel order')
  return {panels,basis,d:panels[0].dist}
}
export function finiteMargin(panel,p,width=1){
  return Math.min(...panel.sides.map(s=>dot(s.inward,p)-width*s.offset))
}
export function ratio(theta){
  const delta=theta-60*Math.floor((theta+30)/60)
  return 1/Math.cos(delta*rad)
}
// Optional playback timing. Ease through the slope changes in the exact fit.
export const eased=p=>p+30/Math.PI*Math.sin(Math.PI*p/30)
export function phaseFor(theta){
  let a=theta-10,b=theta+10
  for(let i=0;i<50;i++){
    const p=(a+b)/2
    if(eased(p)<theta)a=p
    else b=p
  }
  return (a+b)/2
}
export function sizes(d,fit,s,theta,share=0){
  const gain=fit==='contact'?ratio(theta):1
  const width=gain**(-share) // optional redistribution of scale, r/w stays exact
  const radius={nested:s*d,paired:d,contact:width*Math.sqrt(6)/8*gain,square:1/Math.sqrt(2)}[fit]
  return {width,radius,gain}
}
function inspect(panel,points,width,axes,radius,contact){
  const plane=width*panel.dist
  const residual=points.map(p=>dot(panel.n,p)-plane), excess=Math.max(...residual)
  const ids=V.filter(v=>Math.abs(residual[v])<=tol && Math.abs(excess)<=tol)
  const margin=ids.length?Math.min(...ids.map(v=>finiteMargin(panel,points[v],width))):null
  const crossings=[]
  for(const [a,b] of wires){
    if(residual[a]*residual[b]>=0 || Math.min(Math.abs(residual[a]),Math.abs(residual[b]))<=tol)continue
    const t=residual[a]/(residual[a]-residual[b])
    const p=add(mul(points[a],1-t),mul(points[b],t))
    if(finiteMargin(panel,p,width)>=-tol)crossings.push({edge:[a,b],p})
  }
  // Each +/- cap circle has centre +/- axis/sqrt(3) and radius sqrt(2/3).
  const arcExcess=radius*Math.max(...axes.map(e=>{
    const a=Math.min(1,Math.abs(dot(panel.n,e)))
    return a/Math.sqrt(3)+Math.sqrt(2*(1-a*a)/3)
  }))-plane
  const cuts=[]
  if(contact){
    // n·x(t) = A cos(t) + B sin(t) + C on each directed quarter circle.
    const projection=axes.map(e=>dot(panel.n,e)*radius)
    for(const f of flags){
      const d=3-f.j-f.k
      const a=sign(f.v,f.j)*projection[f.j]*Math.sqrt(2/3)
      const b=sign(f.v,d)*projection[d]*Math.sqrt(2/3)
      const target=plane-sign(f.v,f.k)*projection[f.k]/Math.sqrt(3)
      const u=target/Math.hypot(a,b)
      if(Math.abs(u)>1+tol)continue
      const offset=Math.atan2(b,a)
      const alpha=Math.acos(Math.abs(Math.abs(u)-1)<2e-14?Math.sign(u):Math.min(1,Math.max(-1,u)))
      for(const t of [offset-alpha,offset+alpha]){
        // Every circle hit of a cube vertex is already marked by the wire check.
        if(Math.abs(t)>=Math.PI/4-tol)continue
        const p=arc({axes,r:radius},f,.5-2*t/Math.PI)
        const inset=finiteMargin(panel,p,width)
        if(inset>=-tol&&!cuts.some(c=>Math.hypot(...sub(c.p,p))<tol))cuts.push({flag:f.id,p,inset})
      }
    }
  }
  return {ids,margin,excess,arcExcess,crossings,cuts}
}
export function geometry(F,fit,s,theta,share=0){
  const {width,radius,gain}=sizes(F.d,fit,s,theta,share)
  // The +60° axial camera brings the upper panel horizontal. Align a square to it.
  const axes=(fit==='square'?[[1,0,0],[0,1,0],[0,0,1]]:F.basis)
    .map(e=>turn(e,theta-(fit==='square'?60:0)))
  const layers=[1,s].map(k=>{
    const r=k*radius,w=k*width
    const points=P.map(v=>mul(axes.map((e,j)=>mul(e,v[j])).reduce(add),r/Math.sqrt(3)))
    const checks=F.panels.map(panel=>inspect(panel,points,w,axes,r,fit==='contact'))
    return {w,r,points,checks,axes}
  })
  return {layers,gain,innerGap:layers[1].w*F.d-(width*F.d+Math.max(...layers[0].checks.map(c=>c.excess)))}
}
// Parameter u=0..1 follows the outward traversal of one lens boundary.
export function arc({axes,r},{v,j,k},u){
  const d=3-j-k, t=(.5-u)*Math.PI/2
  return mul(add(mul(axes[k],sign(v,k)/Math.sqrt(3)),
    mul(add(mul(axes[j],sign(v,j)*Math.cos(t)),mul(axes[d],sign(v,d)*Math.sin(t))),Math.sqrt(2/3))),r)
}
