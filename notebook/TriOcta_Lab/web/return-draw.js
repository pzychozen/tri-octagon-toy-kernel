// Orthographic view in the folded mesh coordinates. The public shape of
// the wire is the same path() used by the endpoint and flight tests.
import {path,gaps,gapR,gapH,R,r,rad,az,label} from './return-flow.js'
const {sin,cos,PI,min,max,floor,hypot}=Math
const U='#ffb878',L='#72cef9',mint='#59ebcd',rose='#ff87a5'
const sideColor=i=>i>0?U:L
const polar=(a,b,z)=>[a*cos(b),a*sin(b),z],TAU=2*PI
function prep(cv){
 const w=cv.clientWidth,h=cv.clientHeight,d=min(2,devicePixelRatio||1)
 if(cv.width!==Math.round(w*d)||cv.height!==Math.round(h*d)){cv.width=Math.round(w*d);cv.height=Math.round(h*d)}
 const c=cv.getContext('2d')
 c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,w,h);c.lineCap='round';c.lineJoin='round'
 function dot(a,col,sz,ring=0){
  c.beginPath();c.arc(a[0],a[1],sz,0,TAU)
  if(ring){c.lineWidth=ring;c.strokeStyle=col;c.stroke()}else{c.fillStyle=col;c.fill()}
 }
 function text(txt,p,col,align='center',heavy=false){
  c.font=(heavy?'bold ':'')+'11px Consolas,monospace';c.fillStyle=col;c.textAlign=align;c.fillText(txt,...p.slice(0,2))
 }
 return {w,h,c,dot,text}
}
// Rigid display placements. The encounter ledger, shell vertices and recorded
// channel phases are shared by all layers, never written back to the model.
export const layerMax=27
export const layerBounds={
 z:[-100,100,.01],scale:[.1,4,.01],turn:[-180,180,1],tilt:[-180,180,1],
 roll:[-180,180,1],spin:[-2,2,.05],x:[-100,100,.01],y:[-100,100,.01],
 offset:[-4999,4999,1],opacity:[.1,1,.01]
}
export const layerColors=['#62e1cc','#ffb675','#99adff','#fc91b8','#7ed7ff','#dcbdff']
export const makeLayer=(id,props={})=>({
 id,name:'Layer '+id,color:layerColors[(id-1)%layerColors.length],visible:true,torus:true,kernel:true,
 x:0,y:0,z:0,turn:0,tilt:0,roll:0,scale:1,spin:0,offset:0,opacity:1,...props
})
export function newStack(){
 return {version:1,active:2,layers:[makeLayer(2,{z:1.08,turn:30}),makeLayer(1)]}
}
// A lattice indexes ordinary editable layers, never additional kernel states.
export const gridDefault=Object.freeze({nx:3,ny:3,nz:3,xy:2.14,dz:1.11})
export function gridSpec({nx,ny,nz,xy,dz}){
 if(![nx,ny,nz].every(x=>Number.isInteger(x)&&x>0)||nx*ny*nz>layerMax)
   throw Error('Use whole counts from 1 to '+layerMax+' with at most '+layerMax+' layers in total.')
 if(![xy,dz].every(d=>Number.isFinite(d)&&d>=.01&&d<=8)||
    max((nx-1)*xy,(ny-1)*xy,(nz-1)*dz)>200)
   throw Error('Use spacing from 0.01 to 8 and keep centers within ±100.')
 return {nx,ny,nz,xy,dz}
}
export function makeGrid(spec=gridDefault,source=null){
 const grid=gridSpec(spec)
 const {nx,ny,nz,xy,dz}=grid
 const reuse=source?.grid&&source.grid.nx===nx&&source.grid.ny===ny&&source.grid.nz===nz
 const byId=new Map((reuse?source.layers:[]).map(l=>[l.id,l]))
 const layers=[]
 // Number vertical columns from bottom up, from the right as in the six-layer sketch.
 const six=nx===2&&ny===1&&nz===3
 for(let z=nz-1;z>=0;z--)for(let y=0;y<ny;y++)for(let x=nx-1;x>=0;x--){
   const slot=((ny-1-y)*nx+nx-1-x)*nz+z
   const id=six?[1,2,3,6,4,5][slot]:slot+1
   const center=(i,n,d)=>+((i-(n-1)/2)*d).toFixed(6)
   const l=byId.get(id)||makeLayer(id,six?{}:{color:layerColors[((nx-1-x)*2+(ny-1-y)*2+z)%layerColors.length]})
   layers.push({...l,x:center(x,nx,xy),y:center(y,ny,xy),z:center(z,nz,dz)})
 }
 return {version:1,active:reuse?source.active:1,layers,grid}
}
export const inPlane=(l,plane)=>!plane||l[plane.axis]===plane.value
// Fold only exact depth copies of the same pose, tick and components. The active
// layer wins, otherwise show the nearest one. Orbit reveals each copy again.
export function projectionSites(list,active,group){
 if(!group)return list
 const sites=new Map()
 const rounded=n=>Math.round(n*1e8)
 for(const q of list){
   const {l}=q
   const key=[rounded(q.x),rounded(q.y),l.scale,l.turn,l.tilt,l.roll,l.spin,l.offset,l.torus,l.kernel,l.opacity].join('|')
   const prior=sites.get(key)
   if(!prior||l.id===active||(prior.l.id!==active&&q.z>prior.z))sites.set(key,q)
 }
 return [...sites.values()]
}
export function readStack(raw){
 const obj=JSON.parse(raw)
 if(obj?.version!==1||!Array.isArray(obj.layers)||!obj.layers.length||obj.layers.length>layerMax)
  throw Error('Choose a TriOcta stack with 1–'+layerMax+' layers.')
 const ids=new Set()
 const layers=obj.layers.map(a=>{
  const invalid=()=>{throw Error('The stack has a missing or out-of-range layer setting.')}
  if(!Number.isInteger(a?.id)||a.id<1||a.id>layerMax||ids.has(a.id))invalid()
  ids.add(a.id)
  if(typeof a.name!=='string'||a.name.length>32||!a.name.trim()||
     typeof a.color!=='string'||!/^#[a-f0-9]{6}$/i.test(a.color))invalid()
  for(const k of ['visible','torus','kernel'])if(typeof a[k]!=='boolean')invalid()
  if(!a.torus&&!a.kernel)invalid()
  const safe=makeLayer(a.id,{name:a.name.trim(),color:a.color,visible:a.visible,torus:a.torus,kernel:a.kernel})
  for(const [key,[lo,hi,step]] of Object.entries(layerBounds)){
   const v=a[key]
   if(!Number.isFinite(v)||v<lo||v>hi||step===1&&!Number.isInteger(v))invalid()
   safe[key]=v
  }
  return safe
 })
 const layout={version:1,active:ids.has(obj.active)?obj.active:layers[0].id,layers}
 if(obj.grid!=null){
   const g=gridSpec(obj.grid)
   if(g.nx*g.ny*g.nz!==layers.length||max(...ids)!==layers.length)
     throw Error('The grid and layer numbers do not agree.')
   layout.grid=g
 }
 return layout
}
const dot3=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
export function layerFrame(layer,time=0,period=1){
 const a=layer.turn*rad+TAU*layer.spin*time/period,b=layer.tilt*rad,g=layer.roll*rad
 const x=cos(a),y=sin(a),c=cos(b),s=sin(b),u=cos(g),v=sin(g)
 // Rz(a) Ry(b) Rx(g) maps a local point into the common frame.
 const rows=[[x*c,x*s*v-y*u,x*s*u+y*v],[y*c,y*s*v+x*u,y*s*u-x*v],[-s,c*v,c*u]]
 const at=[layer.x,layer.y,layer.z]
 const place=p=>rows.map((row,j)=>at[j]+layer.scale*dot3(row,p))
 return {rows,at,place}
}
// Upper and lower z bounds at the selected tilt. The shell includes the three
// octagons and all gap triangles. Clock markings and orbit guides are overlays.
export function layerSpan(layer,mesh){
 const vertical=layerFrame(layer).rows[2]
 const rr=layer.torus?R*hypot(vertical[0],vertical[1])+r:0
 const heights=layer.kernel?mesh.vertices.map(p=>dot3(p,vertical)):[]
 return [layer.scale*min(-rr,...heights),layer.scale*max(rr,...heights)]
}
function layerBoundsOnScreen(layer,mesh,rows,axis){
 // Continuous local spin may not resize the camera from one tick to the next.
 if(layer.spin)return layer.scale*(layer.torus?R+r:.64)
 const n=[0,1,2].map(j=>rows[0][j]*axis[0]+rows[1][j]*axis[1]+rows[2][j]*axis[2])
 const tor=layer.torus?R*hypot(n[0],n[1])+r:0
 const shell=layer.kernel?max(...mesh.vertices.map(v=>Math.abs(dot3(n,v))),.54):0
 return layer.scale*max(tor,shell)
}
function drawImpacts(ctx,project,impact,sites,visible,sz,t){
 const {c,dot}=ctx
 const ids=new Map(sites.map(q=>[q.l.id,q.l]))
 const all=new Set(visible.map(l=>l.id))
 c.save()
 c.lineCap='round';c.lineJoin='round'
 // A grouped pair of copies can recoil differently. Keep deflected seeds in view.
 const active=impact.seeds.filter(q=>all.has(q.id)).sort((a,b)=>project(a.point)[2]-project(b.point)[2])
 for(const q of active){
   const displacement=hypot(...q.point.map((x,i)=>x-q.guide[i]))*sz
   if(!ids.has(q.id)&&displacement<.5)continue
   const p=project(q.point),guide=project(q.guide),co=sideColor(q.side)
   const scale=min(1,max(.35,sz/145)),size=max(2,4*scale)
   c.globalAlpha=ids.get(q.id)?.opacity??.76
   if(q.trail.length){
     c.beginPath()
     for(const x of q.trail)c.lineTo(...project(x).slice(0,2))
     c.lineTo(p[0],p[1])
     c.lineWidth=2.1*scale;c.strokeStyle=co+'c0';c.stroke()
   }
   if(displacement>1.4){
     c.beginPath();c.setLineDash([2,4]);c.moveTo(guide[0],guide[1]);c.lineTo(p[0],p[1])
     c.strokeStyle='#fcd278af';c.lineWidth=1;c.stroke();c.setLineDash([])
     dot(guide,co+'b4',3,1)
   }
   dot(p,co+'26',size*2.2);dot(p,co,size);dot(p,'#fff',size*.58)
   if(displacement>1.4)dot(p,'#ffdf89a0',max(size+1,sz*impact.radius),1.1)
 }
 // One ring per physical event, even when the camera groups depth copies.
 const marked=new Set()
 for(const hit of impact.events){
   if(!hit.ids.some(i=>all.has(i)))continue
   const age=t-hit.time,p=project(hit.point)
   const key=[p[0],p[1],age*200].map(Math.round).join()
   if(marked.has(key))continue
   marked.add(key)
   const fade=max(0,min(1,1-age/2))
   c.globalAlpha=fade
   dot(p,'#ffdc72',4+age*min(20,sz*.16),2.1)
   dot(p,'#fff8c773',8+age*min(15,sz*.14),1.4)
   dot(p,'#fff8d2',max(1,fade*3.6))
 }
 c.restore()
}
export function stackScene(cv,mesh,s,t,cam,stack,series,impact=null){
 const ctx=prep(cv),{w,h,c,text,dot}=ctx
 if(!w||!h||!mesh)return
 const cp=cos(cam.az),sp=sin(cam.az),ce=cos(cam.el),se=sin(cam.el)
 const right=[cp,-sp,0],up=[-sp*se,-cp*se,ce],depth=[sp*ce,cp*ce,se]
 const visible=stack.layers.filter(l=>l.visible&&inPlane(l,cam.plane))
 if(!visible.length){
  text(cam.plane?'No visible layers in this plane':'All layers hidden',[w/2,h/2],'#a7c0d5')
  return
 }
 const list=visible.map(l=>{
   const time=max(0,min(s.n-1,t+l.offset)),frame=layerFrame(l,time,s.p.period)
   const x=dot3(right,frame.at),y=dot3(up,frame.at)
   return {l,time,frame,x,y,z:dot3(depth,frame.at),dx:layerBoundsOnScreen(l,mesh,frame.rows,right),
           dy:layerBoundsOnScreen(l,mesh,frame.rows,up)}
 })
 const x1=min(...list.map(q=>q.x-q.dx)),x2=max(...list.map(q=>q.x+q.dx))
 const y1=min(...list.map(q=>q.y-q.dy)),y2=max(...list.map(q=>q.y+q.dy))
 const {cx,cy,k}=cam.lock||{cx:(x1+x2)/2,cy:(y1+y2)/2,k:min((w-64)/(x2-x1),(h-66)/(y2-y1))}
 const sz=max(1e-6,cam.zoom*k)
 const project=p=>[w*.5+cam.panX+sz*(dot3(right,p)-cx),h*.5+cam.panY-sz*(dot3(up,p)-cy),dot3(depth,p)]
 if(cam.axis){
   const top=max(...list.map(q=>q.l.z+layerSpan(q.l,mesh)[1]))
   const bottom=min(...list.map(q=>q.l.z+layerSpan(q.l,mesh)[0]))
   const pad=15/sz
   c.save();c.setLineDash([3,6]);c.strokeStyle='#88bad380'
   c.beginPath()
   c.moveTo(...project([0,0,bottom-pad]).slice(0,2));c.lineTo(...project([0,0,top+pad]).slice(0,2))
   c.stroke();c.restore()
 }
 const targets=[],sites=projectionSites(list,stack.active,cam.group)
 const many=cam.group&&sites.length>12
 const near=max(...sites.map(q=>q.z)),far=min(...sites.map(q=>q.z))
 for(const {l,time,frame,dx,z} of sites.sort((a,b)=>a.z-b.z)){
   // Compose the two rigid transforms once, before projecting each wire.
   const at=project(frame.at),active=l.id===stack.active
   const [u,v,d]=[right,up,depth].map((axis,i)=>[0,1,2].map(j=>
    [sz,-sz,1][i]*l.scale*(axis[0]*frame.rows[0][j]+axis[1]*frame.rows[1][j]+axis[2]*frame.rows[2][j])))
   const world=p=>[at[0]+dot3(u,p),at[1]+dot3(v,p),at[2]+dot3(d,p)]
   const fog=many&&!active ? .13+.57*((z-far)/max(1.e-6,near-far))**2:1
   c.save();c.globalAlpha=l.opacity*fog
   rig(ctx,world,mesh,s,time,{...cam,impact,marker:min(1,max(.32,sz*l.scale/150)),shell:l.torus,mesh:l.kernel,focus:cam.focus&&l.kernel,
      labels:cam.labels&&l.kernel&&active,az:cam.az+l.turn*rad},l,series,visible.length)
   c.restore()
   targets.push({id:l.id,x:at[0]-sz*dx-24,y:at[1],color:l.color,active,fog})
 }
 if(impact&&cam.routes)drawImpacts(ctx,project,impact,sites,visible,sz,t)
 // Put clickable tags beside the outline so the central Z vector stays visible.
 const used=[]
 if(cam.tags)for(const item of targets.sort((a,b)=>Number(a.active)-Number(b.active))){
    const stem=[item.x+24,item.y]
    item.x=min(w-18,max(18,item.x))
    item.y=min(h-18,max(18,item.y))
    // Coincident placements and the axial camera may superimpose many centers.
    for(let i=0,oy=item.y;used.some(q=>hypot(item.x-q.x,item.y-q.y)<31);i++){
       if(i>2*h/32+2){item.x+=32;item.y=oy;i=0}
       item.y=max(18,min(h-18,oy+(i%2?1:-1)*(1+floor(i/2))*32))
    }
    used.push(item)
    const {id,x,y,color,active}=item
    c.save();c.strokeStyle=color+'88';c.beginPath()
    c.moveTo(x,y);c.lineTo(...stem);c.stroke();c.restore()
    const d=active?14:12
    c.save();c.globalAlpha=max(.40,item.fog)
    dot([x,y],'#071623e8',d);dot([x,y],color,d,active?2:1)
    if(active)dot([x,y],color+'42',d+3,1)
    text(String(id),[x,y+4],color,'center',true);c.restore()
 }
 return {cx,cy,k,sz,right,up,targets,visible:list.length,sites:sites.length}
}
export function scene(cv,mesh,s,t,cam){
 const ctx=prep(cv),{w,h}=ctx
 if(!w||!h)return
 const a=cam.az,e=cam.el,sz=cam.zoom*min((w-38)/2.6,(h-80)/(2*(r+Math.abs(sin(e))*R+.14)))
 const cp=cos(a),sp=sin(a),ce=cos(e),se=sin(e)
 const world=([x,y,z])=>[w*.5+sz*(cp*x-sp*y),h*.51-sz*(ce*z-se*(sp*x+cp*y)),ce*(sp*x+cp*y)+se*z]
 rig(ctx,world,mesh,s,t,cam)
}
function rig(ctx,world,mesh,s,t,cam,layer,series,count=1){
 const {c,dot,text}=ctx,k=floor(t),f=s.frames[k];if(!f)return
 const a=cam.az,dense=count>4,ink=layer?.color
 function wire(points,color,width=1,fill){
   c.beginPath()
   for(const p of points){const q=world(p);c.lineTo(q[0],q[1])}
   if(fill){c.closePath();c.fillStyle=fill;c.fill()}
   if(color){c.strokeStyle=color;c.lineWidth=width;c.stroke()}
 }
 const loop=(fn,color,width=1,n=72)=>wire(Array.from({length:n+1},(_,i)=>fn(i/n*TAU)),color,width)
 const arc=(fn,l,u,color,width=1,n=45)=>wire(Array.from({length:n+1},(_,i)=>fn(l+(u-l)*i/n)),color,width)
 const turn=t/s.p.period*TAU+s.p.origin*rad
 const tor=(a,b)=>polar(R+r*cos(b),a,r*sin(b))
 const glob=(p,color,scale=1)=>{
   scale*=cam.marker||1
   const v=world(p),b=scale*18,g=c.createRadialGradient(...v.slice(0,2),0,...v.slice(0,2),b)
   g.addColorStop(0,color+'ed');g.addColorStop(.29,color+'66');g.addColorStop(1,color+'00');dot(v,g,b)
   dot(v,color,scale*4.2);dot(v,'#fff',scale*2.3)
 }
 // Wireframe of the external torus. Dim far meridians keep the observer visible.
 if(cam.shell){
  for(let i=0;i<48;i+=dense?4:1){
   const b=TAU*i/48,near=sin(b+a)>0
   loop(u=>tor(b,u),ink?ink+(near?'47':'22'):near?'#528ca359':'#4985a537',.85,dense?24:44)
  }
  for(let i=0;i<24;i+=dense?3:1)loop(b=>tor(b,i*TAU/24),
   ink?ink+(i%6?'2e':'6c'):i%6?'#5b98ad30':'#77acc15c',i%6?.85:1.15,dense?60:120)
  for(let i=0;i<12;i++){
   const u=turn+TAU*i/12,co=i%2?L:U
   dot(world(tor(u,0)),co+'af',i%3?1.6:2.5)
  }
 }
 if(!layer||layer.torus)for(const side of [-1,1]){
  const pole=side>0?f.upper:f.lower
  const col=sideColor(side),open=side>0?f.g.upper.open:f.g.lower.open
  const z=gapH*side
  loop(b=>polar(R,b,z),col+(open?'aa':'55'),1.45,108)
  for(let j=0;j<3;j++){
   const ang=az(j)*rad
   if(!layer||layer.kernel)wire([polar(gapR,ang,z),polar(R,ang,z)],col+(open?'cc':'7e'),1.6)
   const arrow=ang+PI/3
   arc(b=>polar(R,b,z),arrow-pole*.35,arrow,col,2,12)
   const tip=polar(R,arrow,z)
   for(const x of [-.023,.023])wire([tip,polar(R+x,arrow-pole*.067,z)],col,1.6)
  }
 }
 if(cam.focus){
  for(const side of [-1,1])for(let j=0;j<12;j+=dense?3:1)
    loop(b=>polar(.2887+.032*cos(j*TAU/12),b,side*.5+.032*sin(j*TAU/12)),sideColor(side)+'51',1,44)
  for(let i=0;i<14;i+=dense?3:1)loop(b=>polar(.115+.027*cos(i*TAU/14),b,.027*sin(i*TAU/14)),mint+'7e',1,44)
  for(const z of [-1,1])for(let j=0;j<3;j++)wire([polar(.257,az(j)*rad,z*.5),[0,0,0]],mint+'67',1.1)
 }
 if(!layer){c.setLineDash([3,6]);wire([[0,0,-.69],[0,0,.69]],'#aad0e88c');c.setLineDash([])}
 if(mesh&&cam.mesh)for(const scale of [s.p.scale,1]){
  const V=mesh.vertices.map(v=>v.map(x=>x*scale))
  for(const [j,face] of mesh.faces.entries()){
    const pts=face.map(i=>V[i])
    const clocks=layer&&!layer.torus
    const color=clocks&&scale!==1?'#c2adff':ink
    const edge=color?color+(scale===1?'e6':clocks?'bc':'85'):scale===1?'#7ce1dcad':'#9eacff66'
    wire(pts,edge,scale===1?1.25:1,color?color+'0b':'#72c4c909')
    if(clocks&&!dense)for(const p of pts)dot(world(p),edge,1.9)
    // Same clock frame as Observatory. These are the recorded angles of
    // the three channels, distinct from the optional display rotation.
    const arg=series?.['arg'+j]?.[k]
    if(cam.hands&&(scale===1||clocks)&&Number.isFinite(arg)){
      const center=[0,1,2].map(i=>pts.reduce((sum,p)=>sum+p[i],0)/8)
      const edge=pts[2].map((x,i)=>x-pts[1][i]),length=hypot(...edge)
      const point=(a,radius=1)=>center.map((x,i)=>x+.32*scale*radius*(edge[i]/length*cos(a)+(i===2?sin(a):0)))
      loop(point,color+'96',1,dense?24:48)
      if(clocks&&!dense)for(let i=0;i<12;i++){
        const angle=i*TAU/12
        wire([point(angle,.94),point(angle,1.04)],color+'ba',1)
      }
      wire([center,point(arg)],color,1.9);dot(world(center),color,2)
      dot(world(point(arg)),color,3.2);dot(world(point(arg)),'#fff',1.45)
    }
  }
 }
 if(!layer||layer.kernel)for(const side of [1,-1])for(let j=0;j<3;j++){
  const q=world(polar(gapR,az(j)*rad,side*gapH)),lit=f.Z.side===side&&f.Z.j===j
  const col=sideColor(side)
  if(mesh&&cam.mesh)wire(gaps[side>0?0:1][j].map(i=>mesh.vertices[i]),col+'b0',1.4,col+(lit?'70':'16'))
  dot(q,'#0a1729',4.5);dot(q,lit?'#fff':col,lit?3.8:2.5)
  if(cam.labels)text(label(side,j),[q[0]+11,q[1]+(side>0?-7:14)],col,'left',true)
 }
 if(f.Z.valid&&(!layer||layer.kernel)){
  const head=polar(gapR,f.Z.angle*rad,f.Z.side*r)
  wire([[0,0,0],head],mint,2.4);glob(head,mint,.72)
 }
 if(!layer||layer.kernel)glob([0,0,0],mint,.65)
 if(layer&&(!layer.torus||!cam.routes))return
 for(let i=max(0,k-s.p.delay);i<=k;i++){
   const o=s.frames[i].out;if(!o)continue
   const v=min(1,(t-i)/s.p.delay),c1=sideColor(o.side)
   const fn=u=>path(o,u)
   if(cam.routes)arc(fn,0,1,c1+'84',1.3,dense?44:110)
   if(cam.impact)continue
   arc(fn,max(0,v-.21),v,c1+'9f',2.4)
   arc(fn,max(0,v-.07),v,c1,3)
   glob(fn(v),c1,v===1?.8:1.08)
 }
 if(f.flip){
  const q=world(path(f.out,0))
  const unit=cam.marker||1
  dot(q,rose,12*unit,2.3*unit);dot(q,rose+'8f',(19+10*(t-k))*unit,1.8*unit)
 }
}
export function timing(canvas,s,t){
 const {w,h,c,text}=prep(canvas)
 if(!w||!h)return
 const k=floor(t),count=min(w>440?108:55,s.n),lo=max(0,min(k-floor(count*.36),s.n-count)),x0=56,dx=(w-x0-6)/count
 const rows=['Upper','Lower','Out','Back','Flip']
 const dy=(h-28)/5
 for(let j=0;j<5;j++){
  text(rows[j],[0,13+dy*j],'#aebfd1','left')
  c.fillStyle='#1d3044';c.fillRect(x0,3+dy*j,count*dx,dy-4)
 }
 for(let i=0;i<count;i++){
   const f=s.frames[i+lo],x=x0+i*dx
   const lights=[f.g.upper.open&&U,f.g.lower.open&&L,f.out&&sideColor(f.out.side),
    f.due&&(f.verdict==='received'?mint:f.verdict==='rejected'?rose:'#687995'),f.flip&&rose]
   lights.forEach((v,j)=>{if(v){c.fillStyle=v;c.fillRect(x,3+dy*j,max(1,dx-1),dy-4)}})
   if(i%Math.ceil(count/5)===0)text(String(f.t),[x,h-4],'#94aec5','left')
 }
 const x=x0+(t-lo+.5)*dx
 c.fillStyle='#fbfffc';c.fillRect(x-1,0,2,h-19)
 return {lo,dx,x0,count}
}

// In this module so an already running Lab can use its current static route list.
export const {contact,createImpacts}=(()=>{
// Optional stack experiment. A world-space impulse modifies only the copied
// flight positions. The launches, original guide, arrivals and pole state are read-only.


const {min,max,hypot,abs,sqrt,floor,ceil}=Math
const diff=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]]
const along=(a,b,t)=>[a[0]+b[0]*t,a[1]+b[1]*t,a[2]+b[2]*t]
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const blend=(x,y,u)=>along(x,diff(y,x),u)
const eps=1e-10
// First approaching contact over a unit interval. Velocities are per interval.
// Solve |p+t*v|²=d² using the stable form of the smaller root.
function contact(a0,a1,b0,b1,diameter,restitution){
 const p=diff(a0,b0),va=diff(a1,a0),vb=diff(b1,b0),v=diff(va,vb)
 const q=dot(p,v),m=dot(v,v),h=dot(p,p)-diameter*diameter
 if(q>=0||m===0)return null
 const det=q*q-m*h
 if(det<=Number.EPSILON*16*(q*q+abs(m*h)))return null
 const u=h<=0?0:h/(-q+sqrt(det))
 if(u>1+eps)return null
 const time=min(1,u),n=along(p,v,time),nn=dot(n,n)
 if(nn===0||dot(n,v)>=0)return null
 const impulse=-(1+restitution)*dot(n,v)/(2*nn)
 return {time,point:blend(along(a0,va,time),along(b0,vb,time),.5),
   a:along(va,n,impulse),b:along(vb,n,-impulse),closing:-dot(n,v)/sqrt(nn)}
}
function createImpacts(s,layers,{radius=.10,bounce=.90}={}){
 if(!(radius>0&&Number.isFinite(radius)&&bounce>=0&&bounce<=1))throw Error('Invalid seed collision settings')
 const group=layers.filter(l=>l.torus&&l.visible).map(l=>({...l})).sort((a,b)=>a.id-b.id)
 const {period,delay}=s.p,last=s.n-1,diameter=radius*2
 // Approximate the analytic guides by short chords. Increase sampling for rapid turns.
 const rate=max(12,ceil(36*max(0,...group.map(l=>abs(l.spin)))/period),ceil(36/delay))
 const dt=1/rate, stride=rate*12
 let tails=[]
 let index=0,segments=[],recent=[],count=0,kicks=new Map(),contacts=new Set(),skipped=0
 const snapshots=new Map()
 function save(){
   snapshots.set(index,{index,recent:recent.slice(),count,kicks:new Map(kicks),contacts:new Set(contacts),skipped})
 }
 save()
 function rewind(goal){
   let k=floor(max(0,goal-1-2*rate)/stride)*stride
   while(!snapshots.has(k))k-=stride
   const a=snapshots.get(k)
   index=a.index;recent=a.recent.slice();count=a.count;skipped=a.skipped
   kicks=new Map(a.kicks);contacts=new Set(a.contacts);segments=[];tails=[]
 }
 const clamp=x=>max(0,min(last,x))
 function displaced(q,ts,now){
   if(!ts)return q
   let p=q
   for(const a of ts){
     const age=now-a.t
     if(age<=0||age>=a.life)continue
     const fade=(1-age/a.life)**2
     p=along(p,a.dv,age*fade)
   }
   return p
 }
 function step(){
   const begin=index/rate,end=(index+1)/rate
   const list=[],nextKicks=new Map()
   // Offsets are clamped exactly as in the reference renderer.
   for(const l of group){
     const a=clamp(begin+l.offset),b=clamp(end+l.offset)
     const aa=layerFrame(l,a,period),bb=layerFrame(l,b,period)
     for(let i=max(0,floor(a)-delay+1);i<=floor(a);i++){
       const o=s.frames[i]?.out
       if(!o)continue
       const key=l.id+':'+i
       const from=aa.place(path(o,(a-i)/delay)),to=bb.place(path(o,(b-i)/delay))
       const ts=kicks.get(key)
       if(ts?.length){
         const keep=ts.filter(k=>k.t+k.life>end)
         if(keep.length)nextKicks.set(key,keep)
       }
       const x=displaced(from,ts,begin),y=displaced(to,ts,end)
       list.push({id:l.id,start:i,side:o.side,key,from,to,x,y,free:y,still:b===a,guideEnd:last-l.offset,
           finish:i+delay>last?Infinity:i+delay-l.offset,left:min(x[0],y[0]),right:max(x[0],y[0])})
     }
   }
   list.sort((a,b)=>a.left-b.left)
   const hits=[],held=new Set()
   for(let i=0;i<list.length;i++){
     const a=list[i]
     if(a.still)continue
     for(let j=i+1;j<list.length;j++){
       const b=list[j]
       if(b.left>a.right+diameter*1.06)break
       if(a.id===b.id||b.still)continue
       if(abs(a.x[1]-b.x[1])>diameter*1.06+abs(a.y[1]-a.x[1])+abs(b.y[1]-b.x[1])||
          abs(a.x[2]-b.x[2])>diameter*1.06+abs(a.y[2]-a.x[2])+abs(b.y[2]-b.x[2]))continue
       const pair=a.id<b.id?a.key+'|'+b.key:b.key+'|'+a.key
       if(contacts.has(pair)){
         const sep=diff(a.x,b.x)
         if(dot(sep,sep)<(diameter*1.06)**2){held.add(pair);continue}
       }
       const hit=contact(a.x,a.y,b.x,b.y,diameter,bounce)
       if(hit)hits.push({hit,a,b,pair})
     }
   }
   hits.sort((a,b)=>a.hit.time-b.hit.time||a.a.id-b.a.id||a.b.id-b.b.id)
   for(const {hit,a,b,pair} of hits){
     // Binary resolution with time ordering. Conflicting simultaneous contacts
     // are deferred to the next substep and counted, not claimed as solved.
     if(a.breakAt!==undefined||b.breakAt!==undefined){skipped++;continue}
     const time=begin+hit.time*dt
     function reflect(q,velocity){
       const dv=diff(velocity,diff(q.y,q.x)).map(v=>v*rate)
       const life=min(3.5,q.finish-time,q.guideEnd-time)
       q.breakAt=hit.time;q.cross=blend(q.x,q.y,hit.time)
       if(life>eps){
         const impulse={dv,t:time,life}
         q.y=displaced(q.y,[impulse],end)
         if(time+life>end)nextKicks.set(q.key,[...(nextKicks.get(q.key)||[]),impulse])
       }
     }
     reflect(a,hit.a);reflect(b,hit.b)
     recent.push({time,ids:[a.id,b.id],starts:[a.start,b.start],point:hit.point,closing:hit.closing*rate,number:++count})
     held.add(pair)
   }
   kicks=nextKicks;contacts=held;segments=list;index++
   if(index%2===0){
     tails.push({t:end,points:new Map(list.map(q=>[q.key,q.y]))})
     if(tails.length>rate)tails.shift()
   }
   recent=recent.filter(h=>h.time>=end-2-dt-eps)
   if(index%stride===0&&!snapshots.has(index))save()
 }
 function seek(t,ms=Infinity){
    const goal=max(1,ceil(clamp(t)*rate-eps))
    if(goal<index)rewind(goal)
    const end=performance.now()+ms
    while(index<goal){
      step()
      if(index<goal&&ms!==Infinity&&performance.now()>end)return false
    }
    return true
 }
 function at(t){
   t=clamp(t);seek(t)
   const u=max(0,min(1,1+t*rate-index)),seeds=[]
   for(const a of segments){
     if(t>=a.finish-eps)continue
     const f=a.breakAt
     const point=f===undefined?blend(a.x,a.y,u):u<f?blend(a.x,a.cross,u/f):
                      f>=1?a.cross:blend(a.cross,a.y,(u-f)/(1-f))
     const trail=[]
     for(const frame of tails)if(frame.t<t-eps&&frame.t>t-1.6){
       const p=frame.points.get(a.key)
       if(p)trail.push(p)
     }
     seeds.push({id:a.id,start:a.start,side:a.side,point,guide:blend(a.from,a.to,u),trail})
   }
   // On exact integer boundaries include a just-launched seed as well.
   if(index>0&&u>1-eps&&abs(t-Math.round(t))<eps){
     for(const l of group){
       const local=Math.round(t)+l.offset
       const o=s.frames[local]?.out
       if(o&&local>0){
         const point=layerFrame(l,local,period).place(path(o,0))
         seeds.push({id:l.id,start:o.t,side:o.side,point,guide:point,trail:[]})
       }
     }
   }
   const events=recent.filter(h=>t-h.time>=-eps&&t-h.time<=2+eps)
   return {seeds,events,count:count-recent.filter(h=>t+eps<h.time).length,skipped,radius,rate}
 }
 function next(t,span=100){
    seek(t)
    const stop=min(last,t+span)
    while(true){
       const h=recent.find(q=>q.time>t+eps&&q.time<=stop+eps)
       if(h)return h
       if(index>=stop*rate)return null
       step()
    }
 }
 return {at,next,seek,get tick(){return index/rate},rate}
}

return {contact,createImpacts}
})()
