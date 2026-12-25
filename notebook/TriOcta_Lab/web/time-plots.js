import {setup,palette} from './scene.js'
import {TAU,clamp} from './time-math.js'
const [mint,gold,blue,pink,ice,lilac]=palette
const faint='#25384d',quiet='#9fb5cc'
export const colors={offset:mint,shared:gold,external:blue,accum:lilac}
export const fmt=(n,d=4)=>!Number.isFinite(n)?'—':n&&Math.abs(n)<10**(-d)?n.toExponential(2):Number(n.toFixed(d)).toString()
export const times=n=>!Number.isFinite(n)?'—':(n>=1000?n.toLocaleString('en-US',{maximumFractionDigits:2}):fmt(n,4))+'×'
const phase=f=>((f/TAU)%1+1)%1
function text(c,x,y,s,color=quiet,size=11,align='center'){
  c.font=size+'px Consolas, monospace';c.fillStyle=color;c.textAlign=align;c.textBaseline='middle';c.fillText(s,x,y)
}
function line(c,x,y,X,Y,col=faint,width=1,dash=[]){
  c.beginPath();c.setLineDash(dash);c.moveTo(x,y);c.lineTo(X,Y);c.lineWidth=width;c.strokeStyle=col;c.stroke();c.setLineDash([])
}
function dot(c,x,y,r,col,stroke=false){
  c.beginPath();c.arc(x,y,r,0,TAU)
  if(stroke){c.strokeStyle=col;c.lineWidth=1;c.stroke()}
  else{c.fillStyle=col;c.fill()}
}
function glow(c,x,y,col,r=4){
  c.save();c.shadowColor=col;c.shadowBlur=13;dot(c,x,y,r,col);c.restore();dot(c,x,y,r/2,'white')
}
const xy=(x,y,r,a)=>[x+Math.sin(a)*r,y-Math.cos(a)*r]
export function dials(el,a,t){
  const {c,w,h}=setup(el),small=w<520
  const r=Math.min(w*(small?.197:.176),(h-86)/2),y=h/2-3
  if(r<10)return
  const gap=a.gap[t],x0=w/2
  const arc=(x,r,q,color,size)=>{
    c.beginPath();c.arc(x,y,r,-Math.PI/2,q*TAU-Math.PI/2)
    c.strokeStyle=color;c.lineWidth=size;c.stroke()
  }
  line(c,w*.1,y,w*.9,y,'#2b465a',1,[3,5])
  for(const [x,f,v,col,label] of [[w*.234,a.fm[t],a.minus[t],mint,'ρ−'],[w*.766,a.fp[t],a.plus[t],gold,'ρ+']]){
    const grad=c.createRadialGradient(x,y,0,x,y,r)
    grad.addColorStop(0,'#162f43');grad.addColorStop(1,'#0b1725')
    dot(c,x,y,r,grad);dot(c,x,y,r,'#476073',true)
    for(const k of [.28,.55,.72,.94])dot(c,x,y,r*k,'#25394b',true)
    for(let j=0;j<120;j++){
      const ang=TAU*j/120,major=j%10===0
      line(c,...xy(x,y,r*(major?.81:.9),ang),...xy(x,y,r*.94,ang),major?col:'#3b5869',major?1.8:1)
    }
    if(r>75)for(let j=0;j<4;j++)text(c,...xy(x,y,r*.64,TAU*j/4),['0','π/2','π','3π/2'][j],quiet,11)
    arc(x,r+5,1,'#243949',3);arc(x,r+5,v,col,3)
    glow(c,...xy(x,y,r+5,v*TAU),col,3)
    for(let j=1;j<=Math.min(t,22);j++){
      const history=label==='ρ−'?a.fm:a.fp
      c.globalAlpha=(23-j)/35
      dot(c,...xy(x,y,r*.76,history[t-j]),2,col)
    }
    c.globalAlpha=1
    line(c,x,y,...xy(x,y,r*.79,a.fc[t]),'#c2d4eb',1,[3,3])
    const hand=xy(x,y,r*.76,f)
    c.save();c.shadowColor=col;c.shadowBlur=12
    line(c,...xy(x,y,-r*.13,f),...hand,col,2.4);c.restore()
    glow(c,...hand,col);dot(c,x,y,5,col);dot(c,x,y,2,'#122535')
    text(c,x,y-r-25,label+'   '+v.toFixed(7),col,small?12:15)
    text(c,x,y+r+26,'φ  '+(phase(f)*TAU).toFixed(5),ice,small?11:13)
  }
  if(!small){
    const width=Math.min(w*.073,(w*.266-r)-14)
    c.fillStyle='#0c1827';c.beginPath();c.roundRect(x0-width,y-48,width*2,96,10);c.fill()
    c.strokeStyle='#2a4255';c.lineWidth=1;c.stroke()
    text(c,x0,y-29,'Δφ • rad',quiet)
    text(c,x0,y-6,fmt(gap,5),ice,w<670?11:14)
    // Signed position in the observed phase gap range.
    const scale=Math.abs(a.gap[a.ev.phase]||1),dx=(width-8)*gap/scale
    line(c,x0-width+6,y+18,x0+width-6,y+18,'#3a536a',2)
    line(c,x0,y+13,x0,y+23,quiet);line(c,x0,y+18,x0+dx,y+18,pink,2)
    glow(c,x0+dx,y+18,pink,3)
  }else text(c,x0,y+r+57,'Δφ  '+fmt(gap,6)+' rad',pink,12)
}
const L=61
// Logarithmic gain values have a separate rail for exact zeros. Positive
// values below the display range are drawn on its lower limit.
export function trace(el,{series,lo,hi,t,log=false,axis=i=>i,marks=[],threshold=null,top=0,bottom,context,limits}){
  const {c,w,h}=context||setup(el),R=w-22,B=(bottom??h)-25,Y=top+16
  const X=i=>L+(i-lo)/Math.max(1,hi-lo)*(R-L)
  let min=Infinity,max=-Infinity
  for(const [data] of series)for(let i=lo;i<=hi;i++){
    if(!Number.isFinite(data[i]))continue
    max=Math.max(data[i],max);min=Math.min(data[i],min)
  }
  if(max===-Infinity){text(c,w/2,(Y+B)/2,'No valid samples for this window');return}
  if(limits){min=Math.min(min,limits[0]);max=Math.max(max,limits[1])}
  if(log){
    min=-2;max=Math.max(1,Math.ceil(Math.log10(Math.max(1,max,threshold||1))))
  }else if(min===max){min-=.01;max+=.01}
  else {const pad=.06*(max-min);min-=pad;max+=pad}
  const base=log?B-15:B
  const ry=x=>base-(x-min)*(base-Y)/(max-min)
  const y=v=>log?(v===0?B:ry(Math.max(min,Math.log10(v)))):ry(v)
  const count=clamp(Math.floor((base-Y)/31),2,5)
  const ticks=log?[min,0,...Array.from({length:Math.min(max,count-1)},(_,i)=>Math.round(max*(i+1)/Math.min(max,count-1)))]:Array.from({length:count+1},(_,i)=>min+(max-min)*i/count)
  for(const v of ticks){
    const k=ry(v)
    line(c,L,k,R,k,faint)
    text(c,L-8,k,log?(v===min?'≤.01':v<=3?10**v+'×':'1e'+v):fmt(v,Math.abs(max-min)<.1?4:2),quiet,10,'right')
  }
  if(log){text(c,L-8,B,'zero',quiet,10,'right');line(c,L,B,R,B,'#4c445c',1,[2,3])}
  if(!log&&min<0&&max>0)line(c,L,y(0),R,y(0),'#57718a')
  const n=Math.min(Math.max(2,Math.floor((R-L)/110)),8,Math.max(hi-lo,1))
  for(let i=0;i<=n;i++){
    const j=lo+Math.round((hi-lo)*i/n)
    line(c,X(j),Y,X(j),B,'#24394b')
    text(c,X(j),B+14,axis(j),quiet,10,i===n?'right':'center')
  }
  if(threshold!=null)line(c,L,y(threshold),R,y(threshold),gold,1,[5,4])
  for(const [i,color] of marks)if(i!=null&&i>=lo&&i<=hi)line(c,X(i),Y,X(i),B,color,1.1,[3,3])
  for(const [data,col,width=1.7] of series){
    c.beginPath();c.strokeStyle=col;c.lineWidth=width
    let open=false
    for(let i=lo;i<=hi;i++){
      const v=data[i]
      if(!Number.isFinite(v)){open=false;continue}
      if(open&&(!log||!!v===!!data[i-1]))c.lineTo(X(i),y(v))
      else c.moveTo(X(i),y(v))
      open=true
    }
    c.stroke()
    if(log)for(let i=lo;i<=hi;i++)if(data[i]===0&&(i===lo||data[i-1]!==0))dot(c,X(i),B,3,col)
    if(hi-lo<55)for(let i=lo;i<=hi;i++)if(Number.isFinite(data[i]))dot(c,X(i),y(data[i]),2.5,col)
  }
  if(t>=lo&&t<=hi){
    line(c,X(t),Y-4,X(t),B+2,'#cadae8aa')
    for(const [data,col] of series)if(Number.isFinite(data[t])){
      dot(c,X(t),y(data[t]),4.5,'#071522');dot(c,X(t),y(data[t]),3.3,col)
    }
  }
  return x=>clamp(Math.round(lo+(hi-lo)*(x-L)/(R-L)),lo,hi)
}
export function burst(el,a,opt){
  const ctx=setup(el),h=ctx.h/2
  const marks=[[a.ev.clip,gold],[a.ev.reverse,lilac]]
  trace(el,{...opt,marks,context:ctx,bottom:h,series:[[a.gap,pink]]})
  return trace(el,{...opt,marks,context:ctx,top:h,series:[[a.tick,mint]]})
}

function color(v){
  const stops=[[21,32,60],[60,64,125],[44,112,144],[39,176,165],[150,224,167],[255,213,118]]
  const pos=clamp(v,0,1)*5,k=Math.min(4,Math.floor(pos))
  return 'rgb('+stops[k].map((s,i)=>Math.round(s+(pos-k)*(stops[k+1][i]-s))).join(',')+')'
}
export function heat(el,map,index,threshold){
  const {g,cells,best,ranges}=map,{c,w,h}=setup(el)
  const l=47,r=w-20,b=h-34,u=32,dx=(r-l)/g.cols,dy=(b-u)/g.rows
  const x=j=>l+(j+.5)*dx,y=i=>b-(i+.5)*dy
  const high=Math.max(1,Math.log10(cells[best].gain))
  const i=Math.floor(index/g.cols),j=index%g.cols
  // When many rows share one device pixel, display its largest sampled gain.
  const rows=Math.min(g.rows,Math.max(1,Math.floor(b-u))),step=(b-u)/rows
  for(let a=0;a<rows;a++)for(let m=0;m<g.cols;m++){
    let gain=1
    for(let n=Math.floor(a*g.rows/rows);n<Math.floor((a+1)*g.rows/rows);n++)gain=Math.max(gain,cells[n*g.cols+m].gain)
    c.fillStyle=color(Math.log10(gain)/high)
    c.fillRect(l+m*dx,b-(a+1)*step,dx+.4,step+.4)
  }
  const sw=Math.min(170,w*.27)
  for(let a=0;a<sw;a++){c.fillStyle=color(a/sw);c.fillRect(l+19+a,11,1.3,6)}
  text(c,l-4,14,'1×',ice,10,'left');text(c,l+sw+26,14,times(cells[best].gain),gold,11,'left')
  if(w>490)text(c,r,14,'First κ with G ≥ '+threshold+'×',ice,11,'right')
  for(let m=0;m<g.cols;m++){
    if(m%(w<500?6:4)===0||m===g.cols-1)text(c,x(m),b+11,fmt(cells[m].w,4),quiet,10)
    const a=ranges[m][0]?.[0],p=ranges[m-1]?.[0]?.[0]
    if(a==null)continue
    if(p!=null)line(c,x(m-1),y(p),x(m),y(a),'#e7f8ffb0',1.3)
    dot(c,x(m),y(a),2,'#eff9ff')
  }
  for(let n=0;n<=5;n++){
    const a=Math.round(n*(g.rows-1)/5)
    text(c,l-6,y(a),fmt(cells[a*g.cols].k,3),quiet,10,'right')
  }
  text(c,12,14,'κ',gold,13)
  text(c,(l+r)/2,h-6,'ω  ·  logarithmic frequency',ice)
  c.strokeStyle='#b4ddff77';c.lineWidth=1;c.strokeRect(x(j)-dx/2,u,dx,b-u)
  line(c,l,y(i),r,y(i),'#ffdda988',1,[3,3])
  dot(c,x(j),y(i),8,'#071724',true);dot(c,x(j),y(i),6.5,'white',true)
  return (px,py)=>clamp(Math.floor((b-py)/dy),0,g.rows-1)*g.cols+clamp(Math.floor((px-l)/dx),0,g.cols-1)
}
// Contours of the separable primitive on the unwrapped phase plane.
// Cache the background while the playback cursor stays within one turn.
function contours(c,w,h,a,turn){
  const {geo,rho,phi,last,H,U,V}=a
  const f0=turn*TAU-1.5,f1=f0+TAU+.8
  const r0=clamp(Math.min(.34,geo.rc??1,...rho.subarray(0,last+1))-.045,0,.3)
  const r1=clamp(Math.max(.84,geo.rc??0,...rho.subarray(0,last+1))+.05,.89,1-Number.EPSILON)
  const x=f=>46+(w-68)*(f-f0)/(f1-f0),y=r=>h-32-(h-51)*(r-r0)/(r1-r0)
  const nx=170,ny=113,F=i=>f0+(f1-f0)*i/nx,P=j=>r0+(r1-r0)*j/ny
  const rows=Array.from({length:ny+1},(_,j)=>U(P(j))),cols=Array.from({length:nx+1},(_,i)=>V(F(i)))
  const range=Math.max(...rows)-Math.min(...rows)+Math.max(...cols)-Math.min(...cols)
  const low=Math.min(...rows)-Math.max(...cols)
  function level(z,color,dash=[],width=1){
    c.beginPath()
    const cross=(a,b)=>a<=z&&b>z||a>z&&b<=z
    for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){
      const A=rows[j]-cols[i],B=rows[j]-cols[i+1],C=rows[j+1]-cols[i+1],D=rows[j+1]-cols[i]
      let start=false
      function vertex(u,v){
        if(start)c.lineTo(x(F(u)),y(P(v)))
        else c.moveTo(x(F(u)),y(P(v)))
        start=!start
      }
      if(cross(A,B))vertex(i+(z-A)/(B-A),j)
      if(cross(B,C))vertex(i+1,j+(z-B)/(C-B))
      if(cross(C,D))vertex(i+(z-D)/(C-D),j+1)
      if(cross(D,A))vertex(i,j+(z-A)/(D-A))
    }
    c.strokeStyle=color;c.lineWidth=width;c.setLineDash(dash);c.stroke();c.setLineDash([])
  }
  for(let i=Math.ceil(f0);i<f1;i+=w>500?1:2){
    line(c,x(i),19,x(i),h-32,'#233448')
    text(c,x(i),h-19,i,quiet,10)
  }
  for(let i=0;i<=5;i++){
    const j=P(ny*i/5)
    line(c,46,y(j),w-22,y(j),'#233448')
    text(c,39,y(j),j.toFixed(2),quiet,10,'right')
  }
  text(c,12,h/2,'ρ',ice,13);text(c,w/2,h-6,'φ  ·  rad',ice)
  for(let j=1;j<36;j++)level(low+range*(j/36)**1.85,'#355569')
  if(geo.rc>0){
    const r=geo.rc
    if(r>=r0&&r<=r1)line(c,46,y(r),w-22,y(r),lilac,1,[4,5])
    if(geo.center){
      for(const [label,place,col] of [['Center',geo.center,mint],['Saddle',geo.saddle,gold]]){
        const f=place.phi+TAU*turn
        if(label==='Saddle')level(H(r,f),gold,[4,4],1.3)
        if(r<r0||r>r1)continue
        dot(c,x(f),y(r),6,'#0a1623');dot(c,x(f),y(r),5,col,true);dot(c,x(f),y(r),2,col)
        text(c,x(f),y(r)+17,label,col,11)
      }
    }
  }
  level(a.value[0],'#68e4d3a6',[],1.5)
  return {x,y,f0,f1}
}
export function portrait(el,a,t){
  const {c,w,h}=setup(el),turn=Math.floor((a.phi[t]+1.1)/TAU)
  if(!a.bg||a.bg.turn!==turn||a.bg.canvas.width!==el.width||a.bg.canvas.height!==el.height){
    const canvas=document.createElement('canvas')
    canvas.width=el.width;canvas.height=el.height
    const pen=canvas.getContext('2d');pen.setTransform(c.getTransform())
    a.bg={turn,canvas,...contours(pen,w,h,a,turn)}
  }
  const {x,y,f0,f1,canvas}=a.bg
  c.drawImage(canvas,0,0,w,h)
  c.save();c.beginPath();c.rect(46,18,w-68,h-49);c.clip()
  for(let j=Math.max(1,t-130);j<=t;j++){
    if(a.phi[j]<f0-.5||a.phi[j]>f1+.5)continue
    c.globalAlpha=1-(t-j)/131
    line(c,x(a.phi[j-1]),y(a.rho[j-1]),x(a.phi[j]),y(a.rho[j]),mint,2.8)
  }
  c.restore()
  glow(c,x(a.phi[t]),y(a.rho[t]),mint,5)
}
