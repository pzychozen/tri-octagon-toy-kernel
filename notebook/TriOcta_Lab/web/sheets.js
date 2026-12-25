import {setup,palette} from './scene.js'

const TAU=2*Math.PI, lock=.244, [mint,gold,blue]=palette
const ink='#e0eefa',dim='#9aafc7'
const seq=n=>Array.from({length:n},(_,i)=>i)
const sum=a=>a.reduce((v,x)=>v+x,0)
function path(c,points,line,width=1,fill){
  c.beginPath()
  for(const [x,y] of points)c.lineTo(x,y)
  if(fill){c.closePath();c.fillStyle=fill;c.fill()}
  if(line){c.strokeStyle=line;c.lineWidth=width;c.stroke()}
}
function text(c,x,y,s,color=dim,size=12,align='center'){
  c.textAlign=align;c.fillStyle=color;c.font=size+'px Consolas,monospace';c.fillText(s,x,y)
}
function dot(c,[x,y],r,fill,line){
  c.beginPath();c.arc(x,y,r,0,TAU)
  if(fill){c.fillStyle=fill;c.fill()}
  if(line){c.strokeStyle=line;c.lineWidth=1;c.stroke()}
}
export function arrows(canvas,phases){
  const {c,w,h}=setup(canvas)
  if(!phases)return
  const r=Math.min(w*.19,h*.34)
  for(let k=0;k<2;k++){
    const x=w*(.244+.512*k),y=h*.42
    dot(c,[x,y],r,'#0b1420','#334960')
    path(c,[[x-r,y],[x+r,y]],'#22354a')
    path(c,[[x,y-r],[x,y+r]],'#22354a')
    phases.forEach((v,j)=>{
      const t=(k?3:1)*v,dx=Math.cos(t),dy=-Math.sin(t),len=r*(.94-.14*j)
      path(c,[[x,y],[x+len*dx,y+len*dy]],palette[j],2)
      dot(c,[x+len*dx,y+len*dy],3.3,palette[j],'#0b1420')
    })
    text(c,x,h-8,k?'3θ':'θ',dim)
  }
}

// Normalized sheet, with an independently selected angular origin.
export function lift(phases,a,mode){
  const h=phases.map(p=>Math.sin(3*(a-lock+p)))
  if(mode===4)return 2*sum(h.map(u=>u*u))/3
  return mode===0?sum(h)/3:h[mode-1]
}
export function estimate(phases,n){
  let x=0,y=0
  for(let j=0;j<n;j++){
    const a=j*TAU/n,b=3*(a-lock),f=2*lift(phases,a,0)/n
    x+=f*Math.sin(b);y+=f*Math.cos(b)
  }
  return Math.hypot(x-sum(phases.map(t=>Math.cos(3*t)))/3,y-sum(phases.map(t=>Math.sin(3*t)))/3)
}
export function detector(canvas,v){
  const {c,w,h}=setup(canvas)
  if(!v)return
  const r=Math.min(w*.47,h*.34)
  for(const [k,p,col] of [[0,v.A,gold],[1,v.B,mint]]){
    const pts=seq(3).map(i=>{
      const t=-Math.PI/2+k*Math.PI+TAU*i/3
      return [w/2+r*Math.cos(t),h/2+r*Math.sin(t)]
    })
    c.globalAlpha=.28+.72*p
    path(c,pts,col,1+1.6*p,col+'42')
    for(const point of pts)dot(c,point,2.4,col)
    text(c,w/2,h/2+(k? r+14:-r-6),k?'B':'A',col,11)
  }
  c.globalAlpha=1
  dot(c,[w/2,h/2],2+5*v.center,blue)
}
export function sheet(canvas,phases,mode,n,cam,probeAngle=null){
  const {c,w,h}=setup(canvas),sq=mode===4,s=Math.min(w*.375,h*(sq?.385:.415))
  const sn=Math.sin(cam.el),cs=Math.cos(cam.el)
  function project(r,a,z=0){
    const d=r*Math.sin(a+cam.az)
    return [w*.5+s*r*Math.cos(a+cam.az),h*(sq?.53:.50)+s*(d*sn-z*cs),d*cs+z*sn]
  }
  const ring=(r,z=0)=>seq(145).map(j=>project(r,j*TAU/144,z))
  for(let i=1;i<=5;i++)path(c,ring(i*.216),'#25425b')
  for(let j=0;j<24;j++)path(c,[project(.03,j*TAU/24),project(1.08,j*TAU/24)],'#22384c')
  if(!phases){text(c,w/2,h/2,'One or more phases are undefined',gold);return}
  const color=z=>z>0?mint:gold
  const rays=seq(121).map(j=>{
    const a=j*TAU/120,H=lift(phases,a,mode)
    return seq(23).map(i=>{
      const r=.045+.955*i/22
      const z=sq?.30*H:.618*(1-r)**.577*H
      return {p:project(r,a,z),z,a,r}
    })
  })
  const tiles=[]
  for(let j=0;j<120;j++)for(let i=0;i<22;i++){
    const v=[rays[j][i],rays[j+1][i],rays[j+1][i+1],rays[j][i+1]]
    tiles.push([sum(v.map(q=>q.p[2])),v,i,j])
  }
  tiles.sort((a,b)=>a[0]-b[0])
  for(const [,v,i,j] of tiles){
    const [q,b,,d]=v,z=(q.z+b.z)/2
    const f=Math.min(1,Math.abs(z)*1.75)
    const rgb=z>0?[25+f*44,70+f*137,91+f*92]:[92+f*152,60+f*85,53+f*36]
    const tint='rgb('+rgb.map(Math.round).join(',')+')'
    path(c,v.map(u=>u.p),tint,.65,tint)
    c.globalAlpha=.20
    if(i%2===0)path(c,[q.p,b.p],ink,.75)
    if(j%3===0)path(c,[q.p,d.p],ink,.75)
    c.globalAlpha=1
  }
  path(c,ring(1),dim,1.1)
  const points=seq(n).map(j=>{
    const a=TAU*j/n,h=lift(phases,a,mode),p=project(.73,a,(sq?.30:.618*.27**.577)*h)
    path(c,[project(.73,a),p],'#dff6ff8c')
    return [p,h]
  })
  path(c,[...points,points[0]].map(v=>v[0]),'#e2f9ffa8',1.3)
  for(const [p,h] of points)dot(c,p,3.7,color(h),ink)
  if(probeAngle!==null){
    const a=probeAngle+lock
    const p=project(.73,a,(sq?.30:.618*.27**.577)*lift(phases,a,mode))
    path(c,[project(1.055,a),p],ink,1.5)
    dot(c,p,5,ink,'#12233a')
  }
  text(c,16,21,sq?'2 ⟨sin² 3φ⟩  ·  normalized':'Z  ·  0.618 (1 − ρ)^0.577 h',ink,12,'left')
  text(c,16,40,sq?'Sixfold deviation at α = 0.244 rad':'λ = 0.618    γ = 0.577    lock = 0.244 rad',dim,11,'left')
  text(c,16,h-14,sq?'Unsigned   0 – 2':'▲ positive',mint,12,'left')
  if(!sq)text(c,112,h-14,'▼ negative',gold,12,'left')
  text(c,w-16,h-14,'Drag to orbit',dim,11,'right')
}

export const stages=[
  ['Circle','No direction is preferred. The reference ring has the same radius at every angle.'],
  ['Vesica','Equal circles one radius apart define a shared lens and a preferred axis.'],
  ['Partition','Repeated equal-radius chords mark sectors. The subdivision here illustrates one possible construction.'],
  ['Octagon','Eight probes retain both components of a threefold wave. The colored rays are the current phases.'],
  ['Intermediate','Overlay the six and eight directions. The scripts use the middle branch when neither gate fires.'],
  ['Hexagon','Squaring a signed threefold wave removes the sign change every 60°. A single hexagonal ring loses one quadrature.'],
  ['Coarse circle','Blur the sixfold contour. Its contrast decays while the underlying directions stay where they were.']
]
export function cycle(canvas,phases,stage,deg){
  const {c,w,h}=setup(canvas)
  const r=Math.min(w*.34,h*.339),cx=w/2,cy=h*.51
  const pt=(a,k=1)=>[cx+r*k*Math.cos(a),cy-r*k*Math.sin(a)]
  const pts=(n,k=1)=>seq(n+1).map(j=>pt(j*TAU/n,k))
  const attenuation=m=>Math.exp(-.5*(m*deg*Math.PI/180)**2)
  const wave=(m,clr)=>{
    const amp=attenuation(m)
    path(c,seq(289).map(j=>pt(TAU*j/288,.91+.17*amp*Math.cos(m*TAU*j/288))),clr,2.2,clr+'12')
    text(c,w-15,m===6?22:41,m+'×  '+(100*amp).toFixed(1)+'%',clr,12,'right')
  }
  text(c,16,22,'S'+stage+'  /  '+stages[stage][0],ink,13,'left')
  if(stage===1||stage===2){
    const u=r*.79
    const centers=[cx-u/2,cx+u/2]
    for(const x of centers)dot(c,[x,cy],u,'#5be2cd0c',mint)
    const ys=[cy-u*Math.sqrt(3)/2,cy+u*Math.sqrt(3)/2]
    path(c,[[cx,ys[0]],[cx,ys[1]]],gold,1.6)
    path(c,centers.map(x=>[x,cy]),dim)
    for(const y of ys)dot(c,[cx,y],3,gold)
    for(const x of centers)dot(c,[x,cy],3,mint)
    if(stage===2){
      for(const x of centers)for(let j=0;j<6;j++){
        const q=[x+u*Math.cos(j*TAU/6),cy+u*Math.sin(j*TAU/6)]
        path(c,[[x,cy],q],blue)
        dot(c,q,3,blue)
      }
    }
  }else{
    for(const k of [.34,.67,1])dot(c,[cx,cy],r*k,null,k===1?ink:'#20384e')
    if(stage>=3){
      for(const n of stage===3?[8]:stage===4?[8,6]:[6]){
        const col=n===8?gold:mint
        if(stage!==6){
          path(c,pts(n),col,1.5)
          for(const q of pts(n))dot(c,q,4,col)
        }
        wave(n,col)
      }
      if(phases&&stage!==6)phases.forEach((a,j)=>{
        path(c,[[cx,cy],pt(a,.78)],palette[j],2)
        dot(c,pt(a,.78),4,palette[j],ink)
      })
    }
  }
  text(c,cx,h-9,'Illustration  ·  S0 → S1 → S2 → S3 → S4 → S5 → S6',dim,11)
}
