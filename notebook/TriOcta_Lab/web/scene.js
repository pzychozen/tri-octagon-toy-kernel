const TAU=2*Math.PI
const add=(a,b)=>a.map((n,i)=>n+b[i]), mul=(a,x)=>a.map(n=>n*x)
export const palette=['#6cddce','#f8b374','#9cafff','#f487a4','#cad8ef','#bd94ff']
export function setup(el){
  const d=Math.min(window.devicePixelRatio||1,2),w=el.clientWidth,h=el.clientHeight
  if(el.width!==Math.round(w*d)||el.height!==Math.round(h*d)){
    el.width=Math.round(w*d);el.height=Math.round(h*d)
  }
  const c=el.getContext("2d")
  c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,w,h)
  return {c,w,h}
}
export function shells(mesh,scale){
  return [1,scale].map(s=>mesh.vertices.map(p=>mul(p,s)))
}
export function draw(canvas,mesh,run,i,o){
  const {c,w,h}=setup(canvas)
  if(!run||!w||!h)return
  const f=run.series
  if(o.view==='spec')return spectrum(c,w,h,run.rsb,run.rsb_error)
  const ca=Math.cos(o.az),sa=Math.sin(o.az),ce=Math.cos(o.el),se=Math.sin(o.el)
  const z=o.zoom*Math.min(w*.56,h*.615),cx=w/2,cy=h*.498
  function project([x,y,v]){
    const a=ca*x-sa*y,b=sa*x+ca*y
    return [cx+z*a,cy-z*(v*ce+b*se),b*ce-v*se]
  }
  function line(pts,col,width=1,fill=null){
    c.beginPath()
    pts.map(project).forEach(([x,y],j)=>j?c.lineTo(x,y):c.moveTo(x,y))
    if(fill){c.closePath();c.fillStyle=fill;c.fill()}
    c.strokeStyle=col;c.lineWidth=width;c.stroke()
  }
  function dot(pt,color,r=3){
    const [x,y]=project(pt)
    c.fillStyle=color;c.beginPath();c.arc(x,y,r,0,TAU);c.fill()
  }
  function circle(point,n=64){return Array.from({length:n+1},(_,k)=>point(TAU*k/n))}
  c.lineJoin="round";c.lineCap="round"
  for(let k=-10;k<=10;k++){
    const a=k/6
    line([[a,-1.5,-.54],[a,1.5,-.54]],"#28415363",.65)
    line([[-1.5,a,-.54],[1.5,a,-.54]],"#28415363",.65)
  }
  for(let r of [.63,.71])line(circle(t=>[r*Math.cos(t),r*Math.sin(t),-.54]),"#38657a80")
  c.setLineDash([3,6])
  line([[0,0,-.7],[0,0,.72]],"#7291ab88")
  c.setLineDash([])
  if(o.view==='shell'){
    const frames=shells(mesh,o.scale),panels=[]
    frames.forEach((v,s)=>{
      if(s?!o.inner:!o.outer)return
      mesh.faces.forEach((face,j)=>{
        const pts=face.map(k=>v[k]), center=mul(pts.reduce(add),1/8)
        panels.push({pts,s,j,center,depth:project(center)[2]})
      })
    })
    panels.sort((a,b)=>b.depth-a.depth)
    for(const {pts,s,j,center,depth} of panels){
      const col=s?'#ffb072':'#58e5ce'
      const near=depth<0,opacity=near?'ff':'9d'
      line(pts,col+opacity,near?1.8:1.2,col+(near?'14':'09'))
      pts.forEach(p=>dot(p,col+opacity,near?2.45:1.7))
      if(!o.arrows)continue
      // Local u along the bottom edge and vertical v. These are display coordinates.
      const e=add(pts[2],mul(pts[1],-1))
      const u=mul(e,1/Math.hypot(...e))
      const point=(t,r)=>add(center,add(mul(u,r*Math.cos(t)),[0,0,r*Math.sin(t)]))
      const radius=.32*(s?o.scale:1)
      line(circle(t=>point(t,radius)),col+(near?'8c':'5a'),.9)
      for(let k=0;k<12;k++){
        const t=TAU*k/12
        line([point(t,radius*.94),point(t,radius*1.04)],col+'a6',1)
      }
      const a=f["arg"+j][i]
      if(a==null)continue
      const end=point(a,radius)
      c.shadowColor=col;c.shadowBlur=near?8:2
      line([center,end],col+opacity,2)
      dot(center,col,2.5);dot(end,col,4)
      c.shadowBlur=0;dot(end,"#fff",1.6)
    }
    if(o.outer&&o.inner){
      c.setLineDash([2,3])
      mesh.loops[1].forEach(k=>line([frames[0][k],frames[1][k]],"#c6d5df60"))
      c.setLineDash([])
    }
  }else if(o.view==='torus'){
    const xyz=(a,b,r)=>[(2+r*Math.cos(b))*Math.cos(a)/4,(2+r*Math.cos(b))*Math.sin(a)/4,r*Math.sin(b)/4]
    for(let k=0;k<32;k++)line(circle(t=>xyz(TAU*k/32,t,.6)), "#5479926b")
    for(let k=0;k<12;k++)line(circle(t=>xyz(t,TAU*k/12,.6)), "#5479926b")
    for(let j=0;j<3;j++){
      const path=[]
      for(let n=Math.max(0,i-250);n<=i;n++){
        path.push(xyz(j*TAU/3,f['arg'+j][n],.6*(1+.4*Math.log1p(f['mag'+j][n]))))
      }
      line(path,palette[j],1.5);dot(path.at(-1),palette[j],5)
    }
  }else{
    const keys=['Z_vec','Z_macro','Z_chiral']
    const paths=keys.map(k=>Array.from({length:Math.min(i+1,300)},(_,n)=>
        [0,1,2].map(j=>f[k+j][Math.max(0,i-299)+n]||0)))
    const bound=Math.max(1e-14,...paths.flat().map(a=>Math.hypot(...a)))
    paths.forEach((path,j)=>{
      const pts=path.map(p=>mul(p,.62/bound))
      line(pts,palette[j]+'64');line([[0,0,0],pts.at(-1)],palette[j],2);dot(pts.at(-1),palette[j],4)
    })
  }
  // Cartesian camera reference.
  const base=[38,h-33]
  c.font='11px Consolas, monospace';c.textAlign='center'
  ;[[1,0,0],[0,1,0],[0,0,1]].forEach((a,k)=>{
    const [x,y]=project(mul(a,19/z)),dx=x-cx,dy=y-cy
    c.beginPath();c.moveTo(...base);c.lineTo(base[0]+dx,base[1]+dy);c.strokeStyle=palette[k];c.lineWidth=1.5;c.stroke()
    c.fillStyle=palette[k];c.fillText("XYZ"[k],base[0]+dx*1.48,base[1]+dy*1.48+3)
  })
}
function spectrum(c,w,h,rsb,error){
  if(!rsb){c.fillStyle="#bac7d9";c.fillText(error||"Enable RSB and rerun the model.",25,h/2,w-50);return}
  const ox=39,oy=61,bw=(w-64)/rsb.energy.length,bh=(h-100)/12
  c.font='11px Consolas,monospace'
  rsb.energy.forEach((row,i)=>{
    const peak=Math.max(1e-15,...row)
    row.forEach((v,j)=>{
      const r=Math.sqrt(v/peak)
      c.fillStyle='rgb('+Math.round(18+86*r)+','+Math.round(33+201*r)+','+Math.round(51+156*r)+')'
      c.fillRect(ox+bw*i,oy+j*bh,bw+.4,bh+.2)
    })
  })
  c.fillStyle="#b2c6de"
  for(let j=0;j<12;j++)c.fillText(j,13,oy+bh*(j+.63))
  c.fillText("0",ox,h-21);c.fillText("RSB step",w/2-26,h-21);c.fillText(rsb.energy.length-1,w-53,h-21)
}

export function plot(canvas,fields,lines,muted,idx){
  const {c,w,h}=setup(canvas)
  if(!fields||w<90||h<20)return
  const n=fields.t.length, l=56,r=w-16,b=h-22
  const shown=lines.filter(([k])=>!muted.has(k))
  let lo=Infinity,hi=-Infinity
  for(const [k] of shown) for(const v of fields[k])if(v!=null){lo=Math.min(lo,v);hi=Math.max(hi,v)}
  if(!isFinite(lo)){lo=-1;hi=1}
  if(lo===hi){lo--;hi++}
  if(canvas.id==='fbPlot'){lo=Math.min(lo,0);hi=Math.max(hi,0)}
  const X=j=>l+(r-l)*j/Math.max(n-1,1),Y=v=>b-(v-lo)/(hi-lo)*(b-12)
  c.font="11px Consolas,monospace";c.textAlign="right"
  for(let j=0;j<=4;j++){
    const v=lo+(hi-lo)*j/4,y=Y(v)
    const tick=canvas.id==='optPlot'&&hi-lo<.04?v.toPrecision(3):Math.abs(v)<1000?v.toFixed(2).replace(/^-0\.00$/,'0.00'):v.toExponential(0)
    c.fillStyle="#99adc5";c.fillText(tick,l-9,y+4)
    c.fillStyle="#233349";c.fillRect(l,y,r-l,1)
  }
  if(canvas.id==='fbPlot'){
    c.fillStyle='#acc4dd';c.fillRect(l,Y(0),r-l,1)
  }
  for(let j=0;j<=5;j++){
    const k=canvas.id==='optPlot'&&fields.t[0]===360?[0,90,190,290,390,470][j]:Math.round((n-1)*j/5)
    c.textAlign="center";c.fillStyle="#99adc5";c.fillText(+fields.t[k].toFixed(3),X(k),h-5)
  }
  for(const [k,_,col] of shown){
    const vals=fields[k]
    c.strokeStyle=col;c.globalAlpha=.86;c.lineWidth=1.25;c.beginPath()
    let gap=true
    for(let j=0;j<n;j++){
      const v=vals[j]
      if(v==null){gap=true;continue}
      gap?c.moveTo(X(j),Y(v)):c.lineTo(X(j),Y(v));gap=false
    }
    c.stroke()
  }
  c.globalAlpha=1;c.fillStyle="#e5f6fc";c.fillRect(X(idx),6,1,b-3)
  for(const [k,_,col] of shown){
    if(fields[k][idx]==null)continue
    c.beginPath();c.arc(X(idx),Y(fields[k][idx]),3.6,0,TAU);c.fillStyle=col;c.fill();c.lineWidth=1;c.strokeStyle="#071019";c.stroke()
  }
}
