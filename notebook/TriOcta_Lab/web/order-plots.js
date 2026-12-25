import {setup,palette} from './scene.js'
import {trace,fmt} from './time-plots.js'
const [mint,gold,blue,pink,ice,violet]=palette
export const keys=['C','J','M','Z']
export const colors={C:violet,J:mint,M:blue,Z:gold}
export const labels={C:'Chiral',J:'J',M:'Macro',Z:'Total Z'}
export const rules={v5:'Historical v5',centered:'Two-pass',hold:'Finite hold',suffix:'Through end'}
const grid='#293d50',quiet='#a0b6cd',dark='#0c1622'
const clamp=(n,m)=>Math.max(0,Math.min(m,n))
const fmtT=x=>fmt(x,4)
export const val=x=>x==null?'—':x!==0&&(Math.abs(x)<.0001||Math.abs(x)>=1e4)?x.toExponential(2):fmt(x,5)
function text(c,x,y,s,color=quiet,size=11,align='center'){
  c.fillStyle=color;c.font=size+'px Consolas,monospace';c.textAlign=align;c.textBaseline='middle';c.fillText(s,x,y)
}
function line(c,x,y,u,v,col=grid,width=1,dash=[]){
  c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.lineWidth=width;c.strokeStyle=col;c.setLineDash(dash);c.stroke();c.setLineDash([])
}
function mark(c,x,y,col,r=4,diamond=false){
  c.save();c.beginPath()
  if(diamond){c.translate(x,y);c.rotate(Math.PI/4);c.rect(-r,-r,2*r,2*r)}
  else c.arc(x,y,r,0,Math.PI*2)
  c.lineWidth=1.3;c.strokeStyle=dark;c.fillStyle=col;c.fill();c.stroke();c.restore()
}
function span(data){
  let a=Infinity,b=-Infinity
  for(const v of data){a=Math.min(a,v);b=Math.max(b,v)}
  return [a,b]
}
function axis(c,w,h,t,l,r){
  const n=t.length-1,X=i=>l+i/n*(r-l),count=Math.min(n,w<480?3:6)
  for(let j=0;j<=count;j++){
    const i=Math.round(j*n/count)
    line(c,X(i),7,X(i),h-27)
    text(c,X(i),h-13,fmtT(t[i]),quiet,10,j===count?'right':j===0?'left':'center')
  }
  return {X,pick:x=>clamp(Math.round((x-l)/(r-l)*n),n)}
}
export function timeline(el,d,i,channel){
  const {c,w,h}=setup(el),{signals:s,settings:p}=d
  const l=w<480?68:101,r=w-24,H=(h-32)/4
  const {X,pick}=axis(c,w,h,s.t,l,r)
  keys.forEach((k,j)=>{
    const top=5+j*H,col=colors[k],v=s[k],y=top+H/2
    const [a,b]=span(v),Y=x=>y+(b===a?0:(.5-(x-a)/(b-a))*(H-28))
    const ev=d.results[p.method][k],e=ev.event
    if(k===channel){c.fillStyle='#92c7ff0a';c.fillRect(0,top,w,H)}
    if(e!=null){
      c.fillStyle=col+'14';c.fillRect(X(e),top+2,r-X(e),H-4)
      line(c,X(e),top+3,X(e),top+H-3,col,1.2,[3,3])
      mark(c,X(ev.confirm),top+10,col,3.3,true)
    }
    text(c,12,y-10,labels[k],col,w<480?11:13,'left')
    text(c,12,y+10,e==null?'—':'t '+fmtT(s.t[e]),ice,w<480?10:12,'left')
    line(c,l,top+H,r,top+H)
    c.strokeStyle=col;c.lineWidth=1.55;c.beginPath()
    for(let k=0;k<v.length;k++)c.lineTo(X(k),Y(v[k]))
    c.stroke()
    if(e!=null)mark(c,X(e),Y(v[e]),col,i===e?6.2:4.7)
    mark(c,X(i),Y(v[i]),ice,3.5)
  })
  line(c,X(i),5,X(i),h-27,'#cbdae591')
  return (x,y)=>({i:pick(x),key:keys[clamp(Math.floor((y-5)/H),3)]})
}
export function comparison(el,d,i){
  const {c,w,h}=setup(el),t=d.signals.t,l=w<470?82:118,r=w-20,H=(h-32)/4
  const {X,pick}=axis(c,w,h,t,l,r)
  const methods=Object.keys(rules)
  methods.forEach((m,j)=>{
    const y=5+H*(j+.5),v=d.results[m]
    if(m===d.settings.method){c.fillStyle='#6cddce0e';c.fillRect(0,y-H/2,w,H)}
    text(c,10,y-9,rules[m],m===d.settings.method?mint:ice,w<470?9:12,'left')
    text(c,10,y+10,v.delay==null?'unpaired':'Δ '+fmtT(v.delay),quiet,11,'left')
    for(const [k,offset] of [['J',-.19],['Z',.19]]){
      const a=y+H*offset,b=v[k]
      line(c,l,a,r,a,'#38516b',1.1)
      if(b.event==null){
        c.fillStyle=dark;c.fillRect(r-88,a-7,88,14)
        text(c,r-5,a,k+' '+b.reason,quiet,11,'right');continue
      }
      const x=X(b.event),col=colors[k]
      line(c,x,a,X(b.confirm),a,col+'99',2)
      mark(c,X(b.confirm),a,col,b.event===b.confirm?6:3,true)
      mark(c,x,a,col,5.5)
      const str=k+' '+fmtT(t[b.event])
      c.font='11px Consolas,monospace'
      const width=c.measureText(str).width,end=X(b.confirm)
      const anchor=x>l+width+14?x-10-width:(end-x<width+17?end:x)+10
      c.fillStyle=dark;c.fillRect(anchor-2,a-7,width+4,14)
      text(c,anchor,a,str,col,11,'left')
    }
    line(c,l,y+H/2,r,y+H/2)
  })
  line(c,X(i),5,X(i),h-26,'#e0edf577',1,[3,4])
  return (x,y)=>({i:pick(x),method:methods[clamp(Math.floor((y-5)/H),3)]})
}
export function turn(el,d,i,angle=d.settings.angle){
  const {c,w,h}=setup(el),s=d.signals,f=angle*Math.PI/180,small=w<510
  const R=Math.min(w*(small?.27:.235),h*.38),x=w*(small?.33:.3),y=h*.5
  const re=s.real[i],im=s.imag[i],mag=Math.hypot(re,im)
  const a=Math.atan2(im,re),b=a+f
  const px=(f,r)=>x+Math.cos(f)*r,py=(f,r)=>y-Math.sin(f)*r
  for(const r of [.25,.5,.75,1]){
    c.beginPath();c.arc(x,y,r*R,0,2*Math.PI);c.strokeStyle=r===1?'#547189':grid;c.lineWidth=1;c.stroke()
  }
  for(let j=0;j<120;j++){
    const f=Math.PI*j/60,k=j%10===0
    line(c,px(f,R*(k?.93:.97)),py(f,R*(k?.93:.97)),px(f,R),py(f,R),k?quiet:'#35485e')
  }
  text(c,x,y-R-13,'Im',quiet);text(c,x+R+12,y,'Re',quiet)
  line(c,x-R,y,x+R,y,'#4e6378');line(c,x,y-R,x,y+R,'#4e6378')
  if(mag){
    c.beginPath();c.arc(x,y,R*.68,-a,-b,f>0);c.lineWidth=3;c.strokeStyle=gold;c.stroke()
    line(c,x,y,px(a,R),py(a,R),blue,2,[4,3])
    mark(c,px(a,R),py(a,R),blue,4)
    line(c,x,py(b,R),px(b,R),py(b,R),mint,1,[3,3])
    line(c,x,y,x,py(b,R),mint,3)
    line(c,x,y,px(b,R),py(b,R),mint,2)
    mark(c,px(b,R),py(b,R),mint,6);mark(c,x,py(b,R),mint,4)
  }else text(c,x,y,'P = 0',ice)
  const u=w*(small?.81:.76),dy=Math.min(48,h*.155)
  const preview=angle===d.settings.angle?s.J[i]:Math.cos(f)*im+Math.sin(f)*re
  text(c,u,y-2.2*dy,angle+'°',gold,small?18:26)
  for(const [j,[label,value,col]] of [['Im P',im,blue],['Re P',re,gold],['Jψ',preview,mint],['Chiral',s.C[i],violet]].entries()){
    text(c,u,y+(j-1.17)*dy-8,label,quiet,11)
    text(c,u,y+(j-1.17)*dy+9,val(value),col,small?12:15)
  }
  // Unit circle. Drag the tip of the projected product to change ψ.
  return (u,v)=>mag?{angle:Math.round(Math.atan2(Math.sin(Math.atan2(y-v,u-x)-a),Math.cos(Math.atan2(y-v,u-x)-a))*180/Math.PI)}:null
}
export function detail(el,d,i,k,view){
  const {signals:s,settings:p}=d,ev=d.results[p.method][k]
  const opt={lo:0,hi:p.n-1,t:i,axis:j=>fmtT(s.t[j]),marks:[[ev.event,colors[k]],[ev.confirm,ice]]}
  if(view==='projection')opt.series=[[s.imag,blue],[s.real,gold],[s.J,mint]]
  else if(view==='variance'){
    const values=d.curves[k].map(v=>v==null?NaN:v===0?-6:Math.max(-6,Math.min(12,Math.log10(v)-Math.log10(ev.cut))))
    opt.series=[ [values,colors[k]] ];opt.threshold=0
    // Include the threshold even when every window is on the same side.
    opt.limits=[-1,1]
  }else opt.series=[[s[k],colors[k]]]
  return trace(el,opt)
}

export function metricValue(a,m){
  if(m==='delay')return a.mean_delay
  if(m==='failed')return 32-a.finite
  if(m==='missing')return a.finite-a.n
  if(m==='finite'||m==='n')return a[m]
  return a.n?a[m]/a.n:null
}
function ramp(x,hot){
  const a=[22,33,53],b=hot?[240,157,97]:[72,218,201]
  return 'rgb('+a.map((v,i)=>Math.round(v+(b[i]-v)*x)).join(',')+')'
}
export function heat(el,map,q,metric){
  const {c,w,h}=setup(el),l=52,r=w-14,u=33,b=h-38,dx=(r-l)/9,dy=(b-u)/11
  const isDelay=metric==='delay',fraction=['J_first','Z_first','ties'].includes(metric)
  const max=isDelay?15:fraction?1:32
  const tint=v=>ramp(Math.min(1,Math.abs(v)/max),isDelay?v>0:['Z_first','failed','missing'].includes(metric))
  const sw=Math.min(190,w*.39)
  for(let i=0;i<sw;i++){
    c.fillStyle=tint(max*(isDelay?2*i/sw-1:i/sw))
    c.fillRect(l+i,11,1.4,7)
  }
  text(c,l-6,14,isDelay?'−15':'0',ice,10,'right')
  text(c,l+sw+7,14,isDelay?'+15':fraction?'100%':'32',ice,10,'left')
  if(w>435)text(c,r,14,'Hatched · no pair',quiet,11,'right')
  for(let row=0;row<11;row++){
    const y=b-(row+1)*dy
    if(h>230||row%2===0)text(c,l-7,y+dy/2,fmt(map.at(row,q.g,0).eps,3),quiet,10,'right')
    for(let k=0;k<9;k++){
      const v=metricValue(map.at(row,q.g,k),metric),x=l+k*dx
      c.fillStyle=v==null?'#101826':tint(v);c.fillRect(x,y,dx-1.3,dy-1.3)
      if(v==null){
        c.save();c.beginPath();c.rect(x,y,dx-1,dy-1);c.clip()
        for(let j=-dy;j<dx;j+=9)line(c,x+j,y+dy,x+j+dy,y,'#293a4d')
        c.restore()
      }else if(dx>49&&dy>17){
        text(c,x+dx/2,y+dy/2,fraction?fmt(v*100,1)+'%':isDelay?fmt(v,2):v,Math.abs(v)/max>.55?'#081921':ice,11)
      }
    }
  }
  const x=l+q.k*dx,y=b-(q.e+1)*dy
  for(const [color,width] of [['#091827',5],['#fff',2]]){
    c.strokeStyle=color;c.lineWidth=width;c.strokeRect(x+1,y+1,dx-3,dy-3)
  }
  for(let k=0;k<9;k++)if(dx>48||k%2===0)text(c,l+(k+.5)*dx,b+12,map.at(0,q.g,k).k3_scale,quiet,10)
  text(c,9,h/2,'ε',ice,14);text(c,(l+r)/2,h-8,'k₃ scale',ice)
  return (x,y)=>({k:clamp(Math.floor((x-l)/dx),8),e:clamp(Math.floor((b-y)/dy),10)})
}
export function outcome([,ok,j,z]){
  return !ok?'Nonfinite':j==null||z==null?'Incomplete':j<z?'J first':j>z?'Z first':'Tie'
}
export function seedPlot(el,cell,selected){
  const {c,w,h}=setup(el),l=35,r=w-12,b=h-24,dx=(r-l)/32
  const Y=t=>b-(b-13)*t/15
  for(const v of [0,5,10,15]){
    line(c,l,Y(v),r,Y(v))
    text(c,l-7,Y(v),v,quiet,10,'right')
  }
  cell.seeds.forEach((row,i)=>{
    const [seed,ok,j,z]=row,x=l+(i+.5)*dx
    if(i===selected){
      c.fillStyle='#ceeaff19';c.fillRect(x-dx/2,5,dx,b)
      line(c,x,4,x,b,'#c4daed99',1,[2,3])
    }
    if(!ok){
      line(c,x-3,Y(7.5)-3,x+3,Y(7.5)+3,pink,1.6)
      line(c,x+3,Y(7.5)-3,x-3,Y(7.5)+3,pink,1.6)
    }else{
      if(j!=null&&z!=null)line(c,x,Y(j),x,Y(z),j<z?'#438381':'#a87656',2)
      else text(c,x,Y(7.5),'?',ice,12)
      if(j!=null)mark(c,x,Y(j),mint,4)
      if(z!=null)mark(c,x,Y(z),gold,j===z?2.6:4)
    }
    if(i===selected||dx>17||seed%4===0&&Math.abs(i-selected)>1)text(c,x,b+13,seed,i===selected?ice:quiet,10)
  })
  return x=>clamp(Math.floor((x-l)/dx),31)
}
