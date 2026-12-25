// Local canvas views. No source data or run state is modified by camera movement.
export const colors=['#5be2cd','#ffb372','#90abff','#ff8fb3','#bea4fa','#95d982','#64c6ff']
export const color=(s,i)=>s.color||colors[i%colors.length]
const quiet='#9db1c9'
function frame(el){
  const w=el.clientWidth,h=el.clientHeight,scale=Math.min(2,window.devicePixelRatio||1)
  if(!w||!h)return null
  if(el.width!==Math.round(w*scale)||el.height!==Math.round(h*scale)){
    el.width=Math.round(w*scale);el.height=Math.round(h*scale)
  }
  const ctx=el.getContext('2d')
  ctx.setTransform(scale,0,0,scale,0,0);ctx.clearRect(0,0,w,h)
  function stroke(path,c,width=1,dash=[],alpha=1,fill=0){
    if(!path.length)return
    ctx.save();ctx.beginPath()
    for(const p of path)ctx.lineTo(p[0],p[1])
    if(fill){ctx.fillStyle=c;ctx.globalAlpha=fill;ctx.fill()}
    ctx.setLineDash(dash);ctx.lineJoin='round';ctx.lineWidth=width;ctx.strokeStyle=c;ctx.globalAlpha=alpha;ctx.stroke()
    ctx.restore()
  }
  function dot([x,y],r,c){
    ctx.fillStyle=c;ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fill()
    ctx.strokeStyle='#091320';ctx.lineWidth=1;ctx.stroke()
  }
  function text(x,y,v,align='center',c=quiet){
    ctx.font='11px Consolas, monospace';ctx.fillStyle=c;ctx.textAlign=align;ctx.fillText(v,x,y)
  }
  return {w,h,ctx,stroke,dot,text}
}
const fmt=(v,digits=4)=>Number(v.toPrecision(digits)).toString()
const valid=(v,log)=>Number.isFinite(v)&&(!log||v>0)
const forward=(v,log)=>log?Math.log10(v):v
function axis(p,k,from,to,count){
  const log=p[k+'Log'],range=p[k+'Range']
  let a=Infinity,b=-Infinity
  for(const s of p.series)for(const v of s[k])if(valid(v,log)){a=Math.min(a,v);b=Math.max(b,v)}
  if(range)[a,b]=range
  if(!Number.isFinite(a)){a=log?.1:0;b=1}
  a=forward(a,log);b=forward(b,log)
  if(b===a){const pad=Math.abs(a)*.08||1;a-=pad;b+=pad}
  const extra=range?0:(b-a)*(k==='x'?.025:.065)
  const at=v=>from+(v-a+extra)/(b-a+2*extra)*(to-from)
  const labels=p[k+'Ticks']?.map((label,i,ticks)=>[at(a+(b-a)*i/(ticks.length-1)),label])??Array.from({length:count+1},(_,i)=>{
    const v=a+(b-a)*i/count
    const value=log?10**v:Math.abs(v)<(b-a)*1e-12?0:v
    return [at(v),fmt(value,4).length>8?value.toExponential(1):fmt(value,4)]
  })
  return {labels,map:v=>valid(v,log)?at(forward(v,log)):null,zero:!log&&a<0&&b>0?at(0):null}
}
export function drawPlot(el,p,mouse){
  const f=frame(el)
  if(!f)return
  const {ctx,w,h,dot,stroke,text}=f,l=79,r=w-29,b=h-37,t=13
  if(r-l<20||b-t<20)return
  const x=axis(p,'x',l,r,Math.max(1,Math.min(6,Math.floor((r-l)/78))))
  const y=axis(p,'y',b,t,Math.max(2,Math.min(6,Math.floor((b-t)/32))))
  for(const [u,label] of x.labels){stroke([[u,t],[u,b]],'#223145');text(u,b+15,label)}
  for(const [v,label] of y.labels){stroke([[l,v],[r,v]],'#223145');text(l-6,v+4,label,'right')}
  if(y.zero!==null)stroke([[l,y.zero],[r,y.zero]],'#495b71')
  text((r+l)/2,h-4,p.xLabel+(p.xLog?' · log':''))
  ctx.save();ctx.translate(12,(b+t)/2);ctx.rotate(-Math.PI/2);text(0,0,p.yLabel+(p.yLog?' · log':''));ctx.restore()
  let nearest=null
  ctx.save();ctx.beginPath();ctx.rect(l-4,t-4,r-l+8,b-t+8);ctx.clip()
  p.series.forEach((s,j)=>{
    const c=color(s,j),dash=s.style==='dashed'?[6,4]:[]
    let pts=[]
    function flush(){
      if(s.style!=='scatter')stroke(pts,c,1.85,dash)
      if(pts.length===1||['both','scatter'].includes(s.style))for(const pt of pts)dot(pt,s.style==='scatter'?4.1:2.7,c)
      pts=[]
    }
    s.x.forEach((v,i)=>{
      const u=x.map(v),z=y.map(s.y[i])
      if(u===null||z===null){flush();return}
      pts.push([u,z])
      if(mouse){
        const dist=(mouse.x-u)**2+(mouse.y-z)**2
        if(!nearest||dist<nearest.dist)nearest={dist,u,z,c,name:s.name,x:v,y:s.y[i]}
      }
    })
    flush()
  })
  ctx.restore()
  if(nearest){
    const {u,z,c,name,x,y}=nearest
    stroke([[u,t],[u,b]],c,1,[3,4],.8);dot([u,z],4,c)
    const str=name+'  ('+fmt(x,7)+', '+fmt(y,7)+')'
    ctx.font='11px Consolas,monospace'
    const size=Math.min(w-6,ctx.measureText(str).width+18),left=Math.min(w-size-2,Math.max(2,u-size/2)),top=z<h/2?z+12:z-34
    ctx.fillStyle='#050c16';ctx.fillRect(left,top,size,23)
    ctx.fillStyle=c;ctx.textAlign='left';ctx.fillText(str,left+8,top+15,size-14)
  }
}
export function drawScene(el,s,camera){
  const f=frame(el)
  if(!f)return
  const {ctx,w,h,dot,stroke}=f,zoom=camera.zoom*Math.min(w,h)*.46/s.radius
  const c=Math.cos(camera.az),d=Math.sin(camera.az),u=Math.cos(camera.el),v=Math.sin(camera.el)
  const project=([x,y,z])=>[w/2+zoom*(x*c-y*d),h/2-zoom*(z*u+(x*d+y*c)*v),(x*d+y*c)*u-z*v]
  if(s.sphere){
    ctx.beginPath();ctx.arc(w/2,h/2,s.sphere*zoom,0,Math.PI*2)
    ctx.fillStyle='#49789a14';ctx.fill();ctx.strokeStyle='#365275';ctx.stroke()
    for(let j=0;j<3;j++){
      const ring=Array.from({length:121},(_,i)=>{
        const a=i*Math.PI/60,b=[s.sphere*Math.cos(a),s.sphere*Math.sin(a)];b.splice(j,0,0)
        return project(b)
      })
      stroke(ring,'#52738e',1,[3,5],.7)
    }
  }
  for(const path of s.paths.map(p=>({...p,points:p.xyz.map(project)})).map(p=>({...p,depth:p.points.reduce((n,x)=>n+x[2],0)/p.points.length})).sort((a,b)=>b.depth-a.depth)){
    stroke(path.points,path.color,path.width,[],path.opacity,path.fill)
  }
  for(const q of s.dots)for(const pt of q.xyz.map(project))dot(pt,q.size,q.color)
}
