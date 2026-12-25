import {setup,palette} from './scene.js'
import {turn} from './flow-math.js'
const [teal,warm,blue,pink,ice]=palette
const dot=(c,x,y,r,color)=>{c.beginPath();c.arc(x,y,r,0,turn);c.fillStyle=color;c.fill()}
function path(c,ps,color,width=1){
  c.strokeStyle=color;c.lineWidth=width;c.beginPath()
  for(const p of ps)c.lineTo(...p)
  c.stroke()
}
function disk(c,x,y,r,color){
  c.beginPath();c.arc(x,y,r,0,turn);c.lineWidth=1;c.strokeStyle=color;c.stroke()
}
function arrow(c,p,q,color){
  const a=Math.atan2(q[1]-p[1],q[0]-p[0])
  if(Math.hypot(q[1]-p[1],q[0]-p[0])<9)return
  const edge=t=>[q[0]-7*Math.cos(a+t),q[1]-7*Math.sin(a+t)]
  path(c,[edge(-.47),q,edge(.47)],color,1.7)
}
function plane(c,x,y,r,horiz,vert){
  path(c,[[x-r-6,y],[x+r+6,y]],'#34465d')
  path(c,[[x,y-r-6],[x,y+r+6]],'#34465d')
  c.fillStyle='#afc1d8';c.textAlign='left';c.fillText(horiz,x+r+9,y+3);c.fillText(vert,x+6,y-r-2)
}
export function portrait(canvas,data,j,roots,seek){
  const {c,w,h}=setup(canvas)
  if(w<80||h<65)return
  const show=!!roots&&w>470&&h>155
  const cx=show?w*.35:w*.5,cy=h/2,r=Math.min(h*.41,cx-46)
  let high=1
  for(const n of data.norm)high=Math.max(high,n)
  const point=i=>[cx+r*data.x[i]/high,cy-r*data.m[i]/high]
  c.font='12px Consolas,monospace'
  for(let k=1;k<=4;k++)disk(c,cx,cy,r*k/4,k===4?'#446179':'#233c51')
  plane(c,cx,cy,r,'x',roots?'m':'y')
  c.textAlign='left';c.fillStyle='#a6bdd5'
  c.fillText('R '+(high>999?high.toExponential(2):+high.toFixed(3)),13,17)
  const pts=data.x.map((_,i)=>point(i))
  path(c,pts,'#779ac17d',1.7)
  path(c,pts.slice(0,j+1),teal,2.1)
  pts.forEach(([x,y],i)=>{
    if(!roots&&i%15!==0)return
    dot(c,x,y,2.4,i<=j?teal:'#7192b2')
  })
  if(j>0)arrow(c,pts[j-1],pts[j],teal)
  const [x,y]=point(j)
  path(c,[[cx,cy],[x,y]],warm,1.5)
  dot(c,...pts[0],4,blue);dot(c,x,y,6,'#0b1722');dot(c,x,y,4.5,warm)
  if(show){
    const X=w*.8,Y=cy+6,s=Math.min(w*.136,h*.29),limit=Math.max(1,...roots.map(z=>Math.hypot(...z)))
    c.textAlign='center';c.fillStyle=ice;c.fillText('Multipliers',X,Y-s-25)
    disk(c,X,Y,s/limit,'#6586a8')
    plane(c,X,Y,s,'Re','Im')
    roots.forEach(([a,b],i)=>{
      const x=X+s*a/limit,y=Y-s*b/limit
      dot(c,x,y,5,'#0d1725');dot(c,x,y,3.7,i?pink:teal)
    })
    c.textAlign='center';c.fillStyle='#9eb4cc';c.fillText('Unit circle',X,Y+s+24)
  }
  canvas.onpointermove=null;canvas.title='Select the nearest point on the trajectory'
  canvas.onclick=e=>{
    const box=canvas.getBoundingClientRect()
    let best=Infinity,k=0
    pts.forEach(([x,y],i)=>{
      const d=Math.hypot(e.clientX-box.left-x,e.clientY-box.top-y)
      if(d<best){best=d;k=i}
    })
    if(best<30)seek(k)
  }
}
export function matrixHtml(label,D,modes){
  const labels=modes?['C','T1','T2']:['1','2','3']
  const head='<section><h3>'+label+'</h3><div class="flArray"><span></span>'+labels.map(l=>'<span>'+l+'</span>').join('')
  return head+labels.map((l,i)=>'<span>'+l+'</span>'+labels.map((m,j)=>{
    const z=D?.[3*i+j]
    if(!z)return '<div>—</div>'
    const [re,im]=z,mag=Math.hypot(re,im)
    const col=i===j?'60,196,174':'102,135,240'
    return '<div title="'+l+' × '+m+'  |D| '+mag.toFixed(6)+'" style="background:rgba('+col+','+(.06+.6*Math.sqrt(mag))+')">'+
      (Math.abs(re)<.0005?'0.000':re.toFixed(3))+'<small>'+(im<-.0005?'−':'+')+Math.abs(im).toFixed(3)+'i</small></div>'
  }).join('')).join('')+'</div></section>'
}

// Opposite points share a color and a square. Interpolate only the display.
export function lockPortrait(canvas,p,paper,ghost,rotation,switchSign){
  const {c,w,h}=setup(canvas)
  if(w<120||h<90)return
  canvas.onpointermove=null;canvas.onclick=switchSign
  canvas.title='Switch between the scan and paper conventions'
  const narrow=w<500,short=h<204,cy=h*.5,cx=w*(narrow?.246:.267)
  const r=Math.min(cx-(narrow?15:35),(h-(short?38:62))/2)
  const violet='#bd94ff',gray='#8ea8c5'
  const hue=k=>[teal,warm][paper&&p.region==='unit'?1-k:k]
  function text(s,x,y,color,size=12){
    c.font=size+'px Consolas, monospace';c.textAlign='center';c.textBaseline='middle'
    c.fillStyle=color;c.fillText(s,x,y)
  }
  const diamond=([x,y])=>path(c,[[x,y-5],[x+5,y],[x,y+5],[x-5,y],[x,y-5]],violet,1.4)
  function dial(right){
    const X=right?w-cx:cx,power=right?2:1,roots=right?p.squares:p.roots
    const bound=p.outer?p.outer**power:1
    const polar=(phi,R)=>[X+R*Math.cos(phi),cy-R*Math.sin(phi)]
    const marker=([x,y],a)=>polar(Math.atan2(y,x)+power*a,r*Math.hypot(x,y)/bound)
    const fill=c.createRadialGradient(X,cy,0,X,cy,r)
    fill.addColorStop(0,'#0b142047');fill.addColorStop(1,'#142c40a8')
    c.beginPath();c.arc(X,cy,r,0,turn);c.fillStyle=fill;c.fill()
    for(let i=1;i<4;i++)disk(c,X,cy,r*i/4,'#253d51')
    for(let i=0;i<8;i++)path(c,[[X,cy],polar(i*turn/8,r)],i%2?'#24394e':'#3c5469')
    for(let i=0;i<72;i++){
      const t=i*turn/72
      path(c,[polar(t,r-(i%6?2.5:6)),polar(t,r)],i%6?'#3b5369':'#728da6',i%6?1:1.4)
    }
    disk(c,X,cy,r,'#557089')
    if(bound>1){c.setLineDash([4,4]);disk(c,X,cy,r/bound,'#a6badb');c.setLineDash([])}
    if(bound===1&&!short&&!narrow&&w/2-cx-r>60){
      text('1',X+r+15,cy,gray,11);text('−1',X-r-15,cy,gray,11)
    }
    text(right?'Squared · λ':'Locks · x',X,cy-r-(short?10:18),ice,narrow?11:13)
    if(!p.modal){
      const a=p.q>0?0:power*Math.PI/2
      for(const t of right?[a]:[a,a+Math.PI]){
        const [x,y]=polar(t,r)
        disk(c,x,y,7,pink)
        for(const d of [-5,5])path(c,[[x-5,y+d],[x+5,y-d]],pink,1.5)
      }
      text(right?'No mode link':'0 / 0',X,cy+18,pink,narrow?10:12)
      return
    }
    const rectangle=pts=>[pts[0],pts[3],pts[1],pts[2],pts[0]]
    if(ghost){
      const other=roots.map(v=>marker(v,Math.PI/2))
      c.setLineDash([4,5])
      if(!right)path(c,rectangle(other),'#b79af472',1.3)
      else for(const xy of other)path(c,[[X,cy],xy],'#b79af484',1.2)
      c.setLineDash([]);other.forEach(diamond)
    }
    const pts=roots.map(v=>marker(v,rotation))
    if(!right){
      path(c,rectangle(pts),'#88b5c965',1.1)
      if(p.region==='unit'){
        const [x,y]=pts[0],phi=Math.atan2(cy-y,x-X)
        c.beginPath();c.moveTo(X,cy);c.arc(X,cy,r*.63,-phi,0,phi<0)
        c.closePath();c.fillStyle=hue(0)+'16';c.fill()
        c.beginPath();c.arc(X,cy,r*.63,-phi,0,phi<0)
        c.strokeStyle=hue(0);c.lineWidth=1.3;c.stroke()
      }
    }
    pts.forEach((xy,i)=>{
      const color=hue(right?i:Math.floor(i/2))
      path(c,[[X,cy],xy],color,1.7)
      if(right)arrow(c,[X,cy],xy,color)
    })
    dot(c,X,cy,3,ice)
    pts.forEach((xy,i)=>{
      const color=hue(right?i:Math.floor(i/2))
      c.shadowColor=color;c.shadowBlur=9
      dot(c,...xy,narrow?5:6,color);c.shadowBlur=0
      dot(c,...xy,narrow?2.8:3.5,'#102030');dot(c,...xy,1.7,color)
    })
    const read=p.region==='unit'?(power*p.theta*360/turn).toFixed(3)+'°':'R '+bound.toFixed(3)
    text(read,X,cy+r+(short?10:18),p.region==='unit'?hue(0):ice,narrow?11:13)
  }
  dial(false);dial(true)
  const mid=w/2,size=Math.max(12,Math.min(52,mid-cx-r-38))
  if(!narrow){
    path(c,[[mid-size,cy],[mid+size,cy]],gray,1.2)
    arrow(c,[mid-size,cy],[mid+size,cy],gray)
    text('x²',mid,cy-17,ice,17)
    if(p.modal)text('4 → 2',mid,cy+19,gray,12)
  }else text('→',mid,cy,ice,18)
}
