import {setup,palette} from './scene.js'
const [teal,warm,blue,pink]=palette
const label=x=>Math.abs(x)>1e5||x!==0&&Math.abs(x)<.0001?x.toExponential(2):String(+x.toFixed(6))
export function quantile(sorted,q){
  if(!sorted.length)return null
  const j=q*(sorted.length-1),k=Math.floor(j)
  return sorted[k]+(j-k)*(sorted[Math.ceil(j)]-sorted[k])
}
export function outcome(row,key,n){
  if(!row[key])return 3
  if(row.radius_exit<n||row.omega_exit<n)return 2
  return row[key]===n-1?0:1
}
export const dots=[teal,blue,warm,pink]
function axes(canvas,lo,hi,y0,y1,labels){
  const {c,w,h}=setup(canvas),left=50,right=w-26,top=14,bottom=h-29
  const x=j=>left+(right-left)*(j-lo)/(hi-lo),y=v=>bottom-(bottom-top)*(v-y0)/(y1-y0)
  c.font='11px Consolas,monospace';c.lineWidth=1;c.textAlign='right';c.textBaseline='middle'
  const ticks=h<160?2:4
  for(let k=0;k<=ticks;k++){
    const v=y0+(y1-y0)*k/ticks
    const span=y1-y0
    const mark=Math.abs(v)>1000||span<.002&&v!==0?v.toExponential(1):v.toFixed(span>10?1:span<.02?4:span<.2?3:2)
    c.fillStyle='#a6bad4';c.fillText(mark,left-8,y(v),left-10)
    c.strokeStyle='#2a394e';c.beginPath();c.moveTo(left,y(v));c.lineTo(right,y(v));c.stroke()
  }
  c.textAlign='center'
  const m=Math.min(hi-lo,Math.max(1,Math.floor((right-left)/84)))
  const marks=labels||Array.from({length:m+1},(_,i)=>[Math.round(lo+i*(hi-lo)/m)])
  marks.forEach(([j,t,color])=>{
    c.fillStyle=color||'#a9bbd4';c.fillText(t??String(j),x(j),bottom+16)
  })
  const pos=e=>lo+(hi-lo)*(e.clientX-canvas.getBoundingClientRect().left-left)/(right-left)
  return {c,x,y,top,left,right,bottom,pos}
}
function point(c,x,y,r,color){
  c.beginPath();c.arc(x,y,r,0,Math.PI*2);c.fillStyle=color;c.fill()
}
function segment(c,x1,y1,x2,y2,color,dash=[]){
  c.setLineDash(dash);c.strokeStyle=color;c.beginPath();c.moveTo(x1,y1);c.lineTo(x2,y2);c.stroke();c.setLineDash([])
}
export function distribution(canvas,groups,active,chosen,key,n,dt,coverage,choose){
  const count=groups.length
  const value=r=>coverage?r.radius_count/n:r[key]*dt
  const columns=groups.map(group=>{
    const values=group.map(value).sort((a,b)=>a-b)
    return [.1,.5,.9].map(q=>quantile(values,q))
  })
  const stride=Math.max(1,Math.ceil(count*62/(canvas.clientWidth-70)))
  const ix=groups.indexOf(active)
  const labels=groups.flatMap((g,i)=>i===ix||i%stride===0&&Math.abs(ix-i)>=stride?[[i,label(g[0].g),i===ix?teal:null]]:[])
  const {c,x,y,top,left,right,bottom,pos}=axes(canvas,-.5,count-.5,0,coverage?1:(n-1)*dt,labels)
  const width=x(1)-x(0)
  c.fillStyle='#5be2cd0c';c.fillRect(x(ix-.45),top,width*.9,bottom-top)
  segment(c,x(ix),top,x(ix),bottom,'#5be2cd70',[4,5])
  c.beginPath()
  for(let i=0;i<count;i++)c.lineTo(x(i),y(columns[i][0]))
  for(let i=count-1;i>=0;i--)c.lineTo(x(i),y(columns[i][2]))
  c.fillStyle='#76adc736';c.closePath();c.fill()
  const points=[]
  groups.forEach((rows,i)=>{
    rows.forEach(r=>{
      const px=x(i)+Math.min(65,width*.65)*(((r.seed+1)*.61803398875)%1-.5),py=y(value(r))
      point(c,px,py,1.8,dots[outcome(r,key,n)]+'70')
      points.push({px,py,r})
    })
  })
  c.lineWidth=2;c.strokeStyle=teal;c.beginPath()
  columns.forEach((q,i)=>c.lineTo(x(i),y(q[1])));c.stroke()
  columns.forEach((q,i)=>{point(c,x(i),y(q[1]),5,'#0c1421');point(c,x(i),y(q[1]),3.4,teal)})
  const sel=points.find(v=>v.r===chosen)
  if(sel){point(c,sel.px,sel.py,5,'#fff');point(c,sel.px,sel.py,3,'#12253a')}
  function nearest(e){
    const box=canvas.getBoundingClientRect()
    let a=e.clientX-box.left,b=e.clientY-box.top,d=70,found
    for(const p of points){
      const distance=(a-p.px)**2+(b-p.py)**2
      if(distance<d){d=distance;found=p.r}
    }
    return found
  }
  canvas.onpointermove=e=>{
    const r=nearest(e)
    canvas.title=r?'Seed '+r.seed+' · g '+r.g+' · '+(coverage?'Z fraction ':'last t ')+label(value(r)):'Select coupling g'
  }
  canvas.onclick=e=>{
    const r=nearest(e)
    choose(groups[Math.max(0,Math.min(count-1,Math.round(pos(e))))][0].g,r?.seed)
  }
  return columns[ix]
}

export function lines(canvas,series,defs,idx,zoom,limits,jump,opts={}){
  const n=series[defs[0][0]].length,span=Math.min(n,zoom||n)
  const lo=Math.max(0,Math.min(n-span,idx-Math.floor(span/2))),hi=lo+span-1
  const {c,x,y,top,left,right,bottom,pos}=axes(canvas,lo,hi,...limits,opts.labels)
  const clip=v=>Math.max(limits[0],Math.min(limits[1],v))
  if(opts.level!=null){
    segment(c,left,y(opts.level),right,y(opts.level),warm+'ad',[4,4])
    c.fillStyle=warm;c.textAlign='right';c.fillText(opts.level,right-3,y(opts.level)-8)
  }
  for(const [j,color] of opts.markers||[])if(j>=lo&&j<=hi)segment(c,x(j),top,x(j),bottom,color,[4,3])
  const values=[]
  defs.forEach(([k,,color],s)=>{
    const a=series[k]
    c.lineWidth=1.65;c.strokeStyle=color;c.beginPath()
    c.setLineDash(opts.steps&&s%2||opts.dash===k?[5,4]:[])
    let prev=null
    for(let j=lo;j<=hi;j++){
      const v=a[j]
      if(v==null){prev=null;continue}
      if(prev==null)c.moveTo(x(j),y(clip(v)))
      else if(opts.steps)c.lineTo(x(j),y(clip(prev)))
      c.lineTo(x(j),y(clip(v)));prev=v
    }
    c.stroke();c.setLineDash([])
    if(span<=55)for(let j=lo;j<=hi;j++)if(a[j]!=null)point(c,x(j),y(clip(a[j])),2.5,color)
    if(a[idx]!=null)values.push([y(clip(a[idx])),color])
  })
  c.lineWidth=1;segment(c,x(idx),top,x(idx),bottom,'#e7f0ff9c')
  values.forEach(([py,color])=>{point(c,x(idx),py,4.5,'#09121e');point(c,x(idx),py,3,color)})
  const sample=e=>Math.max(lo,Math.min(hi,Math.round(pos(e))))
  canvas.onpointermove=e=>{
    const j=sample(e)
    canvas.title=(opts.sampleLabel?.(j)??'#'+j)+'  '+defs.map(([k,t])=>t+' '+(series[k][j]==null?'—':label(series[k][j]))).join(' · ')
  }
  canvas.onclick=e=>jump(sample(e))
}
