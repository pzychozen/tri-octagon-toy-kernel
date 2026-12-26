import {field,stability,range,atGrid} from './focus-field.js'
import {fit} from './focus-fit.js'
const {cos,sin,PI,sqrt,hypot,min,max,log}=Math,turn=2*PI
const aqua='#65f2d0',gold='#ffbb78',blue='#9eafff',pink='#ff8f9e'
const colors=[aqua,gold,blue]
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i))
function context(canvas){
 const d=min(devicePixelRatio||1,2),w=canvas.clientWidth,h=canvas.clientHeight
 if(canvas.width!==Math.round(w*d)||canvas.height!==Math.round(h*d)){
  canvas.width=Math.round(w*d);canvas.height=Math.round(h*d)
 }
 const c=canvas.getContext('2d')
 c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,w,h)
 c.font='12px Consolas, monospace';c.lineJoin='round';c.lineCap='round'
 function line(points,stroke,width=1,fill){
   c.beginPath()
   for(const [x,y] of points)c.lineTo(x,y)
   if(fill){c.closePath();c.fillStyle=fill;c.fill()}
   if(stroke){c.strokeStyle=stroke;c.lineWidth=width;c.stroke()}
 }
 function dot([x,y],r,stroke,fill,width=1){
   c.beginPath();c.arc(x,y,r,0,turn)
   if(fill){c.fillStyle=fill;c.fill()}
   if(stroke){c.strokeStyle=stroke;c.lineWidth=width;c.stroke()}
 }
 function text(s,x,y,color='#aec1d6',align='left'){
  c.textAlign=align;c.fillStyle=color;c.fillText(s,x,y)
 }
 return {c,w,h,line,dot,text}
}
const polar=(r,t,z)=>[r*cos(t),r*sin(t),z]
function probeAt(v,t){
 const list=v.track
 if(t>=v.t)return [v.x,v.z]
 let j=1;while(j<list.length-1&&list[j][2]<t)j++
 const a=list[j-1],b=list[j],q=(t-a[2])/(b[2]-a[2])
 return [a[0]+(b[0]-a[0])*q,a[1]+(b[1]-a[1])*q]
}
export function diagram(canvas,p,mesh,view,result,t){
 const {c,w,h,line,dot,text}=context(canvas),g=fit(p)
 if(!w||!h)return
 const section=view.plane!=='orbit',close=view.plane==='core'
 const az=view.az,el=view.el,cp=cos(az),sp=sin(az),ce=cos(el),se=sin(el)
 const extent=max(g.top,p.R+p.a,g.sphereRadius)
 const scale=min((h-34)/2,w*.43)/(close?max(.085,1.24*(p.r+p.b)):extent)*(section?1:view.zoom)
 const X=w/2,Y=h/2
 function project([x,y,z]){
   if(section)return [X+x*scale,Y-z*scale,y]
   const s=sp*x+cp*y
   return [X+scale*(cp*x-sp*y),Y-scale*(ce*z-se*s),ce*s+se*z]
 }
 const path=(f,n=96)=>arr(n+1,i=>project(f(turn*i/n)))
 if(view.sphere){
   c.setLineDash([4,6]);dot([X,Y],g.sphereRadius*scale,'#778fb659');c.setLineDash([])
 }
 if(!section&&view.shell&&mesh)for(const face of mesh.faces){
   line([...face,face[0]].map(i=>project(mesh.vertices[i])),'#7cbfe14d',1.1,'#7cbfe106')
 }
 c.setLineDash([3,6]);line([[X,10],[X,h-10]],'#59708a88');line([[16,Y],[w-16,Y]],'#59708a66');c.setLineDash([])
 const tubes=[[p.R,p.a,p.H,gold],[p.R,p.a,-p.H,gold],[p.r,p.b,0,aqua]]
 if(section){
   if(view.force){
    for(let u=-13;u<=13;u++)for(let v=-14;v<=14;v++){
      const x=u*22/scale,z=v*22/scale
      if(tubes.some(([R,a,H])=>hypot(Math.abs(x)-R,z-H)<a))continue
      const {fx,fz}=field(p,x,z),l=hypot(fx,fz)
      if(l<1e-8)continue
      const dx=fx/l,dy=-fz/l,[px,py]=project([x,0,z]),tx=px+dx*5,ty=py+dy*5
      line([[px-dx*4,py-dy*4],[tx,ty]],'#7797b26e')
      line([[tx-3*dx+2*dy,ty-3*dy-2*dx],[tx,ty],[tx-3*dx-2*dy,ty-3*dy+2*dx]],'#7797b26e')
    }
   }
   for(const [R,a,z,col] of tubes){
     const active=z!==0||p.strength!==0||!view.force
     const pts=[-1,1].map(s=>project([s*R,0,z]))
     line(pts,col+'73')
     for(const q of pts){
        dot(q,a*scale,active?col:'#778899',active?col+'28':'#132436',2)
        dot(q,1.9,null,col)
     }
   }
   for(const s of [1,-1]){
    const pts=[[-g.rim,s*p.H],[-p.q,s*p.g],[p.q,s*p.g],[g.rim,s*p.H],[-g.rim,s*p.H]]
    line(pts.map(([x,z])=>project([x,0,z])),g.clear?'#d1e3ff':pink,1.65,'#99abff10')
   }
   if(close&&g.valid)for(const sign of [-1,1]){
    c.setLineDash([3,3]);line([project([sign*p.r,0,0]),project([sign*g.waistRho,0,g.waistZ])],aqua);c.setLineDash([])
   }
 }else{
   // Each meridian is a circular tube section. Draw back halves before the cone.
   const parts=[]
   for(const [R,a,z,col] of tubes){
    const n=76,m=16,waist=z===0
    const tint=waist?(p.strength===0&&view.force?[70,87,101]:[63,232,202]):[255,163,86]
    const grid=arr(n,i=>arr(m,j=>project(polar(R+a*cos(turn*j/m),turn*i/n,z+a*sin(turn*j/m)))))
    for(let i=0;i<n;i++)for(let j=0;j<m;j++){
       const l=(i+1)%n,q=(j+1)%m
       const pts=[grid[i][j],grid[l][j],grid[l][q],grid[i][q]]
       const phase=turn*(i+.5)/n+az,theta=turn*(j+.5)/m
       const k=.39+.21*cos(theta)*sin(phase)+.32*sin(theta)+.06*cos(phase*3)
       const color='rgba('+tint.map(x=>Math.round(x*max(.18,k))).join(',')+',.87)'
       parts.push({pts,depth:pts.reduce((s,x)=>s+x[2],0)/4-z*se,color,col,i,j})
    }
   }
   parts.sort((a,b)=>a.depth-b.depth)
   function half(front){
     for(const f of parts)if((f.depth>0)===front){
       line(f.pts,f.color,.7,f.color)
       if(f.i%4===0)line([f.pts[0],f.pts[3]],f.col+'95',.9)
       if(f.j%4===0)line([f.pts[0],f.pts[1]],f.col+'99',.8)
     }
   }
   half(false)
   for(const s of [1,-1]){
     for(let i=0;i<36;i++){
       const a=i*turn/36-PI/6,b=a+turn/36
       line([[g.rim,a,p.H],[p.q,a,p.g],[p.q,b,p.g],[g.rim,b,p.H]].map(([r,o,z])=>project(polar(r,o,s*z))),null,1,'#79adff0b')
       const special=i%12===0
       line([project(polar(g.rim,a,s*p.H)),project(polar(p.q,a,s*p.g))],special?colors[i/12]:'#a6cbf032',special?1.9:.7)
     }
     for(const k of [0,.25,.5,.75,1]){
       line(path(t=>polar(p.q+(g.rim-p.q)*k,t,s*(p.g+(p.H-p.g)*k))),'#8dbee65c')
     }
     for(let j=0;j<3;j++){
       const pt=project(polar(g.rim,-PI/6+j*turn/3,s*p.H))
       dot(pt,3.4,'#0c1c27',colors[j])
       if(s===1)text('ABC'[j],pt[0],pt[1]-11,colors[j],'center')
     }
   }
   half(true)
 }
 dot([X,Y],max(2,p.q*scale),'#fbfeff9f','#f7fbff24')
 if(view.force){
   for(const v of result.paths){
    const f=(x,z)=>project(section?[x*v.side,0,z]:polar(x,v.phi,z))
    const pts=v.track.map(([x,z])=>f(x,z)),col=v.status==='escape'?pink:colors[v.i]
    line(pts,col+'aa',1.3)
    dot(pts[0],2,col)
    const pt=f(...probeAt(v,t))
    c.shadowColor=col;c.shadowBlur=10;dot(pt,3.2,col,'#fff',1.4);c.shadowBlur=0
   }
 }
 if(section){
   const bar=close?.05:.1
   line([[16,h-18],[16+bar*scale,h-18]],'#9cb9d2',1.5);text(bar+' w',16,h-25)
 }
}
export const tones={focus:'#42cfbd',radial:'#607de0',axial:'#f1ae68',marginal:'#eeeeee',unstable:'#ca6287',displaced:'#ae80ea'}
export function mapBox(w,h){return {x:60,y:10,W:w-75,H:h-37}}
export function drawMap(canvas,p){
 const {c,w,h,line,text,dot}=context(canvas)
 const {x,y,W,H}=mapBox(w,h)
 if(W<5||H<5)return
 const {minR,maxR,minS,maxS}=range,ix=r=>x+W*(r-minR)/(maxR-minR),iy=s=>y+H-H*log(s/minS)/log(maxS/minS)
 const N=97,M=73
 for(let i=0;i<N;i++)for(let j=0;j<M;j++){
   const q=atGrid({...p,tilt:0},i/(N-1),j/(M-1))
   c.fillStyle=!fit(q).valid?'#253445':tones[stability(q).state]
   c.fillRect(x+W*i/N,y+H*(M-j-1)/M,W/N+.45,H/M+.45)
 }
 for(let i=0;i<N;i++){
  const q=atGrid(p,i/(N-1),.5)
  if(!fit(q).fits){c.fillStyle='#0712239a';c.fillRect(x+W*i/N,y,W/N+.5,H)}
 }
 for(const r of [.06,.10,.14,.18,.22]){
  line([[ix(r),y],[ix(r),y+H]],'#0a112343');text(r.toFixed(2),ix(r),h-8,'#aec1d6','center')
 }
 for(const s of [.00008,.0008,.008,.08]){
  const v=iy(s)
  line([[x,v],[x+W,v]],'#0a112343');text(String(s),x-7,v+4,'#aec1d6','right')
 }
 if(p.strength>0&&p.strength>=minS&&p.strength<=maxS){
   const at=[ix(p.r),iy(p.strength)]
   dot(at,6,'#05121b','#fff',2);dot(at,2,null,'#0c1627')
 }
}
