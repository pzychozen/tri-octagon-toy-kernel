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
export function scene(cv,mesh,s,t,cam){
 const {c,w,h,dot,text}=prep(cv)
 if(!w||!h)return
 const k=floor(t),f=s.frames[k];if(!f)return
 const a=cam.az,e=cam.el,sz=cam.zoom*min((w-38)/2.6,(h-80)/(2*(r+Math.abs(sin(e))*R+.14)))
 const cp=cos(a),sp=sin(a),ce=cos(e),se=sin(e)
 const world=([x,y,z])=>[w*.5+sz*(cp*x-sp*y),h*.51-sz*(ce*z-se*(sp*x+cp*y)),ce*(sp*x+cp*y)+se*z]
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
   const v=world(p),b=scale*18,g=c.createRadialGradient(...v.slice(0,2),0,...v.slice(0,2),b)
   g.addColorStop(0,color+'ed');g.addColorStop(.29,color+'66');g.addColorStop(1,color+'00');dot(v,g,b)
   dot(v,color,scale*4.2);dot(v,'#fff',scale*2.3)
 }
 // Wireframe of the external torus. Dim far meridians keep the observer visible.
 if(cam.shell){
  for(let i=0;i<48;i++){
   const b=TAU*i/48,near=sin(b+a)>0
   loop(u=>tor(b,u),near?'#528ca359':'#4985a537',.85,44)
  }
  for(let i=0;i<24;i++)loop(b=>tor(b,i*TAU/24),i%6?'#5b98ad30':'#77acc15c',i%6?.85:1.15,120)
  for(let i=0;i<12;i++){
   const u=turn+TAU*i/12,co=i%2?L:U
   dot(world(tor(u,0)),co+'af',i%3?1.6:2.5)
  }
 }
 for(const side of [-1,1]){
  const pole=side>0?f.upper:f.lower
  const col=sideColor(side),open=side>0?f.g.upper.open:f.g.lower.open
  const z=gapH*side
  loop(b=>polar(R,b,z),col+(open?'aa':'55'),1.45,108)
  for(let j=0;j<3;j++){
   const ang=az(j)*rad
   wire([polar(gapR,ang,z),polar(R,ang,z)],col+(open?'cc':'7e'),1.6)
   const arrow=ang+PI/3
   arc(b=>polar(R,b,z),arrow-pole*.35,arrow,col,2,12)
   const tip=polar(R,arrow,z)
   for(const x of [-.023,.023])wire([tip,polar(R+x,arrow-pole*.067,z)],col,1.6)
  }
  if(cam.focus)for(let j=0;j<12;j++)loop(b=>polar(.2887+.032*cos(j*TAU/12),b,side*.5+.032*sin(j*TAU/12)),col+'51',1,44)
 }
 if(cam.focus){
  for(let i=0;i<14;i++)loop(b=>polar(.115+.027*cos(i*TAU/14),b,.027*sin(i*TAU/14)),mint+'7e',1,44)
  for(const z of [-1,1])for(let j=0;j<3;j++)wire([polar(.257,az(j)*rad,z*.5),[0,0,0]],mint+'67',1.1)
 }
 c.setLineDash([3,6]);wire([[0,0,-.69],[0,0,.69]],'#aad0e88c');c.setLineDash([])
 if(mesh&&cam.mesh)for(const scale of [s.p.scale,1]){
  const V=mesh.vertices.map(v=>v.map(x=>x*scale))
  for(const face of mesh.faces)wire(face.map(i=>V[i]),scale===1?'#7ce1dcad':'#9eacff66',scale===1?1.25:1,'#72c4c909')
 }
 for(const side of [1,-1])for(let j=0;j<3;j++){
  const q=world(polar(gapR,az(j)*rad,side*gapH)),lit=f.Z.side===side&&f.Z.j===j
  const col=sideColor(side)
  if(mesh&&cam.mesh)wire(gaps[side>0?0:1][j].map(i=>mesh.vertices[i]),col+'b0',1.4,col+(lit?'70':'16'))
  dot(q,'#0a1729',4.5);dot(q,lit?'#fff':col,lit?3.8:2.5)
  if(cam.labels)text(label(side,j),[q[0]+11,q[1]+(side>0?-7:14)],col,'left',true)
 }
 if(f.Z.valid){
  const head=polar(gapR,f.Z.angle*rad,f.Z.side*r)
  wire([[0,0,0],head],mint,2.4);glob(head,mint,.72)
 }
 glob([0,0,0],mint,.65)
 for(let i=max(0,k-s.p.delay);i<=k;i++){
   const o=s.frames[i].out;if(!o)continue
   const v=min(1,(t-i)/s.p.delay),c1=sideColor(o.side)
   const fn=u=>path(o,u)
   if(cam.routes)arc(fn,0,1,c1+'84',1.3,110)
   arc(fn,max(0,v-.21),v,c1+'9f',2.4)
   arc(fn,max(0,v-.07),v,c1,3)
   glob(fn(v),c1,v===1?.8:1.08)
 }
 if(f.flip){
  const q=world(path(f.out,0))
  dot(q,rose,12,2.3);dot(q,rose+'8f',19+10*(t-k),1.8)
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
