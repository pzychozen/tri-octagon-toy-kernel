import {pen,spatial} from './cube-plots.js'
import {flags,arc,geometry,rad} from './cube-math.js'
import {array} from './harmonic-math.js'
import {mod} from './inner-gate.js'
export const teal='#63ecd2',blue='#65bfff',pink='#ff799a',gold='#ffb36a',violet='#c4a6ff',ink='#e4f3ff',muted='#93abc5'
const tau=Math.PI*2
const seq=(n,f)=>array(n+1,i=>f(i/n))
function circle(P,x,y,r,col=muted,alpha=.45){
  P.line(seq(96,t=>[x+r*Math.cos(t*tau),y+r*Math.sin(t*tau)]),col,1,alpha)
}
function dial(P,x,y,r){
  for(const s of [.5,1])circle(P,x,y,r*s)
  for(let i=0;i<48;i++){
    const a=i*tau/48,b=i%12?.95:0
    P.line([[x+b*r*Math.cos(a),y+b*r*Math.sin(a)],[x+r*Math.cos(a),y+r*Math.sin(a)]],muted,1,.36)
  }
}
const format=x=>Math.abs(x)<1e-8?'0':Number(x.toPrecision(3)).toString()
export function chart(P,xs,series,{cursor,zero=true,shade=[],lo,hi,dots=false,marker=false,percent=false,suffix='',digits=0}={}){
  const {w,h,line,label,dot,c}=P
  const left=53,right=w-23,top=16,bottom=h-26
  const values=series.flatMap(a=>a.y).filter(Number.isFinite)
  const min=lo??Math.min(...values,zero?0:Infinity),max=hi??Math.max(...values,zero?0:-Infinity)
  const span=Math.max(max-min,1e-10)
  const X=t=>left+(right-left)*(t-xs[0])/(xs.at(-1)-xs[0])
  const Y=v=>bottom-(bottom-top)*(v-min)/span
  for(const [a,b,col] of shade){
    c.fillStyle=col;c.fillRect(X(a),top,X(b)-X(a),bottom-top)
  }
  const ny=h<160?2:4
  for(let i=0;i<=ny;i++){
    const v=min+span*i/ny,y=Y(v)
    line([[left,y],[right,y]],muted,1,.22)
    label(percent?Math.round(v*100)+'%':format(v),[27,y],muted,10)
  }
  if(min<0&&max>0)line([[left,Y(0)],[right,Y(0)]],ink,1,.65)
  const nx=w>520?6:3
  for(let i=0;i<=nx;i++){
    const v=xs[0]+(xs.at(-1)-xs[0])*i/nx
    label(Number(v.toFixed(digits))+suffix,[X(v),h-9],muted,10)
    line([[X(v),top],[X(v),bottom]],muted,1,.14)
  }
  for(const {y,color,dash=[]} of series){
    let segment=[]
    for(let i=0;i<xs.length;i++){
      if(Number.isFinite(y[i]))segment.push([X(xs[i]),Y(y[i])])
      if(!Number.isFinite(y[i])||i===xs.length-1){
        if(segment.length)line(segment,color,2.1,1,dash)
        if(dots)for(const p of segment)dot(p,3.7,color,'#122638')
        segment=[]
      }
    }
  }
  if(cursor!=null&&cursor>=xs[0]&&cursor<=xs.at(-1)){
    line([[X(cursor),top-5],[X(cursor),bottom]],ink,1.2,.75,[3,4])
    if(marker){
      let i=0
      for(let j=1;j<xs.length;j++)if(Math.abs(xs[j]-cursor)<Math.abs(xs[i]-cursor))i=j
      for(const a of series)if(Number.isFinite(a.y[i]))dot([X(cursor),Y(a.y[i])],4,a.color,ink)
    }
  }
}
export const seekChart=(e,lo,hi)=>lo+(hi-lo)*Math.max(0,Math.min(1,(e.offsetX-53)/(e.currentTarget.clientWidth-76)))
function gateFace(P,F,S,D){
  const {w,h,line,dot,label}=P,p=D.g.panels[S.panel],N=F.panels[S.panel]
  const project=([x,y,z])=>[-N.n[1]*x+N.n[0]*y,z]
  const draw=(center,size,zoom)=>{
    const paths=D.ids.map(id=>p.arcs[id])
    const f=flags[D.ids[0]],curve=(id,u)=>project(arc(D.g.inner,flags[id],u))
    const a=curve(f.id,0),b=curve(f.id,1)
    const r=zoom?size/Math.max(.1,Math.abs(b[0]-a[0]),Math.abs(b[1]-a[1])):size
    const pos=([x,y])=>[center+r*(x-(zoom?(a[0]+b[0])/2:0)),h/2-r*(y-(zoom?(a[1]+b[1])/2:0))]
    if(!zoom){
      const panel=N.pts.map(q=>pos(project(q)))
      line(panel.concat([panel[0]]),teal,1.4,.78,[],'#1f405840')
      line([pos([-.46,0]),pos([.46,0])],muted,1,.4,[3,4])
      line([pos([0,-.46]),pos([0,.46])],muted,1,.4,[3,4])
      for(const q of p.arcs){
        line(seq(32,t=>pos(curve(q.id,t))),muted,1,.18)
        if((q.active||q.tangent)&&!D.ids.includes(q.id))paths.push(q)
      }
    }
    line([pos(a),pos(b)],muted,1.2,.7,[4,4])
    for(const q of paths){
      const C=t=>pos(curve(q.id,t))
      line(seq(64,C),q.id===D.ids[0]?teal:q.id===D.ids[1]?blue:gold,zoom?3:1.8)
      if(q.cuts.length===2){
        const [first,last]=q.cuts.map(c=>c.u)
        line(seq(32,t=>C(first+(last-first)*t)),pink,zoom?5:3)
      }
      for(const cut of q.cuts)dot(C(cut.u),zoom?5:3.2,q.tangent?gold:pink,'#091827')
    }
    if(zoom)for(const [v,q] of [[a,f.v],[b,f.end]]){
      const [x,y]=pos(v)
      dot([x,y],4,ink)
      label(q,[x+(x<center?-14:14),y],ink,13)
    }
  }
  if(w<=490&&p.arcs.some(a=>(a.active||a.tangent)&&!D.ids.includes(a.id))){
    draw(w/2,Math.min(h*.76,w*.74),false)
    label('PANEL '+S.panel,[w/2,h-12],muted,11)
    return
  }
  if(w>490){
    draw(w*.23,Math.min(h*.76,w*.37),false)
    line([[w*.46,16],[w*.46,h-16]],muted,1,.23)
    label('PANEL '+S.panel,[w*.23,h-12],muted,11)
  }
  const scale=w>490?.54:1
  draw(w*(1-scale/2),Math.min(h*.68,w*scale*.72),true)
  label('LENS  '+p.arcs[D.ids[0]].start+' – '+p.arcs[D.ids[0]].end,[w*(1-scale/2),h-12],muted,11)
}
function gateGrid(P,D){
  const {w,h,line,label,dot}=P
  for(const [i,g] of D.grids.entries()){
    const y=h*(.27+.43*i),start=20,end=w-20
    const counts=g.histogram.slice(1).map((v,k)=>v+' '+['single','double','triple'][k]).join('  ·  ')
    label(g.offset.toFixed(3)+'°  ·  '+counts,[w/2,y-25],ink,w>480?12:10)
    line([[start,y],[end,y]],muted,1,.45)
    for(const e of g.events){
      const x=start+(end-start)*e.theta/360
      const ids=e.ids[0]
      const color=ids.length===3?violet:ids.length===2?pink:ids.length?teal:muted
      line([[x,y-5],[x,y+5]],color,1,.45)
      ids.forEach((id,k)=>dot([x,y+8*k],3.5,color,'#17293d'))
      if(e.touch[0].length)dot([x,y+12],2,gold)
    }
  }
  label('0°    ·    Relative turn    ·    360°',[w/2,h-12],muted,10)
}
function polar(P,D,S){
  const {w,h,line,label,dot}=P
  const x=w*.29,y=h*.49,r=Math.min(w*.215,h*.37)
  const values=D.ring.pooled,peak=Math.max(...values)
  dial(P,x,y,r)
  for(const row of D.ring.raw){
    const max=Math.max(...row.values),k=row.r/D.ring.raw.at(-1).r
    line(seq(values.length,t=>{
      const a=t*tau,b=r*k*row.values[Math.round(t*values.length)%values.length]/max
      return [x+b*Math.cos(a),y-b*Math.sin(a)]
    }),teal,1.4,.35+.6*k)
  }
  label('5 RINGS',[x,h-12],muted,10)
  const X=w*.76
  dial(P,X,y,r)
  const m=D.ring.modes[S.order-1],z=Math.max(1e-10,m.lab.mag)
  for(const [v,c] of [[m.moving,gold],[m.lab,blue]]){
    if(v.phase===null)continue
    const q=[X+.94*r*v.re/z,y-.94*r*v.im/z]
    line([[X,y],q],c,c===gold?4:2)
    dot(q,c===gold?6:3,c)
  }
  label(m.lab.phase===null?'PHASE UNDEFINED':'UNIT PHASORS',[X,h-12],muted,10)
}
function corridors(P,S,D){
  const {w,h,line,dot,label}=P
  const r=Math.min(w*.14,h*.355),y=h*.48
  D.path.tracks.forEach((track,i)=>{
    const x=w*(i+.5)/3
    const point=(a,b)=>[x+r*b*Math.cos(a*rad),y-r*b*Math.sin(a*rad)]
    dial(P,x,y,r)
    for(const v of D.path.targets){
      line(seq(20,t=>point(v-15+30*t,.92)),teal,6,.38)
      line([point(v,.76),point(v,1.02)],teal,1.5)
    }
    const {pos,head}=track[S.tick-1]
    for(const [angle,color,k] of [[pos,blue,.87],[head,gold,.66]]){
      line([[x,y],point(angle,k)],color,2)
      dot(point(angle,k),4,color)
    }
    label('BODY '+(i+1),[x,h-14],muted,11)
  })
}
function silhouettes(P,D){
  const {w,h,line,label}=P
  D.outlines.forEach(({points,name},i)=>{
    const x=w*(i+.5)/3,y=h*.48,r=Math.min(w*.135,h*.345)
    const outline=Array.from(new Map(points.map(([a,b])=>[[a,b].join(),[a,b]])).values())
      .filter(([a,b])=>Math.hypot(a,b)>.999)
      .sort(([a,b],[c,d])=>Math.atan2(b,a)-Math.atan2(d,c))
      .map(([a,b])=>[x+r*a,y-r*b])
    const color=[teal,gold,blue][i]
    dial(P,x,y,r)
    line(outline.concat([outline[0]]),color,2.2,1,[],color+'13')
    label(name,[x,h-13],color,12)
  })
}

export function plots(upper,lower,F,S,D){
  const A=pen(upper),B=pen(lower)
  if(S.page==='cube-gate'){
    if(S.lens==='3D'){
      const G=geometry(F,'contact',S.s,S.theta,S.share)
      spatial(upper,F,{...S,fit:'contact',page:0,panels:true,outer:true,inner:true,zoom:S.zoom,
        labels:false,dual:false,arcs:false,guides:false,sphere:false},G,{...D.g.panels[S.panel],pair:D.ids})
    }else if(S.lens==='Grid')gateGrid(A,D)
    else gateFace(A,F,S,D)
    const {xs,series,shade}=D.chart
    chart(B,xs,series,{cursor:S.theta,shade,suffix:'°',marker:true,digits:2})
  }else if(S.page==='rings'){
    polar(A,D,S)
    const xs=array(361,i=>i)
    const gain=D.ring.pooled
    chart(B,xs,[{y:gain.concat(gain[0]),color:teal}],{cursor:S.theta,marker:true,suffix:'°'})
  }else if(S.page==='ring-sampling'){
    const series=D.series
    chart(A,D.xs,series,{cursor:S.height,marker:true,dots:true,digits:2})
    chart(B,D.densities,D.methods.map((r,i)=>({color:[teal,gold,blue][i],y:r.map(x=>x[S.relative?'relative':'mag'])})),
      {dots:true,cursor:S.density,marker:true,digits:1})
  }else if(S.page==='corridors'){
    corridors(A,S,D)
    const ys=S.scope==='Archive'?[D.archive.position.avg,D.archive.heading.avg]:D.sweep.curves
    chart(B,D.lambdas,ys.map((y,i)=>({y,color:i?gold:blue})),{dots:true,percent:true,cursor:S.lambda,marker:true,zero:false,digits:2})
  }else if(S.page==='cube-modes'){
    silhouettes(A,D)
    const values=D.profiles.find(a=>a.key===S.signal).values
    const shown=values.concat(values[0])
    chart(B,shown.map((_,i)=>i*.1),[{color:blue,y:shown}],{zero:S.signal!=='size',marker:true,suffix:'°',cursor:S.theta})
  }else{
    const {cut,read,test}=D.trial
    const selected=test[S.rule].example,xs=selected.map(v=>v.tick)
    const mark=[[cut,xs.length,'#ffb36a13']]
    chart(A,xs,[{color:teal,y:selected.map(e=>e.plus)},{color:gold,y:selected.map(e=>e.minus)}],{cursor:cut+read,shade:mark})
    chart(B,xs,[{color:gold,y:selected.map(e=>e.magnitude*.6)},{color:blue,y:selected.map(e=>e.link)}],{shade:mark,hi:1.15})
  }
}
