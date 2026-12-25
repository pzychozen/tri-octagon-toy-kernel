import {setup,palette} from './scene.js'
import {measure,DEG} from './probe-math.js'
const [mint,gold,blue,pink,ice,violet]=palette
const grid='#2b4256',quiet='#9cb5cb',dark='#0c1724',cream='#ebf5ff'
export const colors=[mint,blue,violet]
export const fmt=(v,n=3)=>!Number.isFinite(v)?'—':v!==0&&(Math.abs(v)<.0001||Math.abs(v)>=1e5)?v.toExponential(2):String(+v.toFixed(n))
export const pct=(x,n)=>n?fmt(100*x/n,1)+'%':'—'
export const denom=(g,k)=>g.n*(['six','hits','space','twelve'].includes(k)?3:1)
function label(c,x,y,s,col=quiet,size=11,align='center',bold=false){
  c.fillStyle=col;c.textAlign=align;c.textBaseline='middle'
  c.font=(bold?'bold ':'')+size+'px Consolas,monospace';c.fillText(String(s),x,y)
}
function line(c,x,y,a,b,col=grid,width=1,dash=[]){
  c.beginPath();c.moveTo(x,y);c.lineTo(a,b);c.strokeStyle=col;c.lineWidth=width;c.setLineDash(dash);c.stroke();c.setLineDash([])
}
function circle(c,x,y,r,col,fill=false,width=1){
  c.beginPath();c.arc(x,y,Math.max(r,0),0,Math.PI*2)
  if(fill){c.fillStyle=col;c.fill()}else{c.strokeStyle=col;c.lineWidth=width;c.stroke()}
}
function poly(c,points,col,fill,width=1,dash=[]){
  c.beginPath();for(const p of points)c.lineTo(...p)
  c.closePath();c.fillStyle=fill;c.fill();c.strokeStyle=col;c.lineWidth=width;c.setLineDash(dash);c.stroke();c.setLineDash([])
}
function arrow(c,x,y,u,v,color,w=2.2){
  const a=Math.atan2(v-y,u-x),g=w*3.6
  line(c,x,y,u-Math.cos(a)*3,v-Math.sin(a)*3,color,w)
  poly(c,[[u,v],...[a-.43,a+.43].map(f=>[u-g*Math.cos(f),v-g*Math.sin(f)])],color,color)
}
function dial(c,x,y,r,q,m,overlay){
  const point=(a,f=1)=>[x+r*f*Math.cos(a/DEG),y-r*f*Math.sin(a/DEG)]
  const projection=f=>[0,120,240].map(a=>point(q*30+a+f,.88))
  circle(c,x,y,r,dark,true)
  for(const k of [.33,.66,.88,1])circle(c,x,y,k*r,k===1?'#58718a':grid)
  for(let a=0;a<360;a+=3){
    const major=a%30===0,ray=a%60===0
    line(c,...point(a,major?.91:.972),...point(a),major?ice:'#375168')
    if(major){
      const strong=overlay==='twelve'||overlay==='six'&&ray
      line(c,x,y,...point(a,.9),strong?'#93afcbac':'#23374b',strong?1.45:1,strong?[]:[2,4])
      if(r>101||a%90===0)label(c,...point(a,1.128),a+'°',ray?ice:quiet,10)
    }
  }
  if(overlay==='pair')poly(c,projection(180),'#94aafa93','#7185bd0d',1.4,[5,4])
  const assigned=projection(0)
  poly(c,assigned,gold,'#ffb3720d',1.7)
  assigned.forEach(([u,v],b)=>{
    circle(c,u,v,4,gold,true)
    if(overlay==='body')label(c,...point(q*30+b*120,.74),'ABC'[b],gold,13,'center',true)
  })
  m.angles.forEach((a,b)=>{
    if(!Number.isFinite(a))return
    const [u,v]=point(a,.856),col=overlay==='body'?colors[b]:mint
    c.save();c.shadowColor=col;c.shadowBlur=7;arrow(c,x,y,u,v,col,r>115?2.6:2);c.restore()
    if(overlay==='body')label(c,...point(a,.57),'ABC'[b],col,13,'center',true)
  })
  circle(c,x,y,4,cream,true)
}
function vote(c,x,y,r,q,m){
  const point=(a,f)=>[x+f*r*Math.cos(a/DEG),y-f*r*Math.sin(a/DEG)]
  circle(c,x,y,r,dark,true)
  const phase=q%4*90
  c.beginPath();c.moveTo(x,y);c.arc(x,y,r,(-phase-45)/DEG,(-phase+45)/DEG)
  c.fillStyle='#f5b36b22';c.fill()
  for(const f of [.5,1])circle(c,x,y,r*f,grid)
  for(let a=0;a<360;a+=90){
    line(c,x,y,...point(a+45,1),quiet,1,[3,4])
    const col=a===phase?gold:quiet
    label(c,...point(a,1+13/r),a/90,col,12)
  }
  circle(c,...point(phase,.93),3.5,gold,true)
  if(m.mag>1e-12)arrow(c,x,y,...point(phase+3*m.delta,Math.max(.06,m.mag)),mint)
  circle(c,x,y,2,ice,true)
}
export function compass(el,q,m,overlay){
  const {c,w,h}=setup(el),narrow=w<510,x=w*.325,y=h*.5
  const R=Math.max(8,Math.min(w*.245,(h-21)*.421)),rx=w*.801,r=Math.min(w*.107,h*.19)
  dial(c,x,y,R,q,m,overlay)
  line(c,w*.63,18,w*.63,h-18)
  const size=narrow?10:12
  label(c,rx,h*.086,narrow?'H₃  ·  CLASS':'THIRD HARMONIC  H₃',quiet,size)
  vote(c,rx,h*.415,r,q,m)
  label(c,rx,h*.76,'|H₃|  '+fmt(m.mag,4),mint,narrow?13:18)
  label(c,rx,h*.865,(narrow?'Class ':'Target '+q%4+'   →   Read ')+(m.cls<0?'?':m.cls),cream,narrow?11:14)
  return null
}
export function range(n,at,span,first=1){
  const size=Math.min(n-first,span||n),lo=Math.max(first,Math.min(n-size,at-Math.floor(size*.5)))
  return [lo,lo+size-1]
}
function axis(c,w,h,lo,hi,left,right,tick=i=>i){
  const count=Math.min(w<500?3:6,hi-lo),X=i=>left+(i-lo)/Math.max(1,hi-lo)*(right-left)
  for(let k=0;k<=count;k++){
    const i=lo+Math.round(k*(hi-lo)/Math.max(1,count))
    line(c,X(i),10,X(i),h-25)
    label(c,X(i),h-12,tick(i),quiet,10,k===0?'left':k===count?'right':'center')
  }
  return {X,pick:x=>Math.max(lo,Math.min(hi,Math.round(lo+(hi-lo)*(x-left)/(right-left))))}
}
function dataLine(c,X,Y,a,lo,hi,col,width=1.6,dots=false,circular=false){
  c.lineWidth=width;c.strokeStyle=col;c.beginPath()
  let active=false
  for(let i=lo;i<=hi;i++){
    if(!Number.isFinite(a[i])){active=false;continue}
    if(!active||circular&&Math.abs(a[i]-a[i-1])>60)c.moveTo(X(i),Y(a[i]))
    else c.lineTo(X(i),Y(a[i]))
    active=true
  }
  c.stroke()
  if(dots||hi-lo<42)for(let i=lo;i<=hi;i++)if(Number.isFinite(a[i]))circle(c,X(i),Y(a[i]),2.2,col,true)
}
export function gates(el,s,at,span,p){
  const {c,w,h}=setup(el),l=w<490?71:112,r=w-16,H=(h-34)/4
  const [lo,hi]=range(s.n,at,span),{X,pick}=axis(c,w,h,lo,hi,l,r)
  const names=['Stage','Z norm','Turn','Reset'],cols=[blue,mint,gold,violet]
  const values=[s.stage[at],fmt(s.norm[at]),s.eligible[at]?fmt(s.turn[at],1)+'°':'masked',['no','stage','turn','both'][s.cause[at]]]
  const log=v=>Math.log10(Math.max(1e-20,v))
  let low=log(p.floor)-.5,high=low+1
  for(let i=lo;i<=hi;i++){low=Math.min(low,log(s.norm[i]));high=Math.max(high,log(s.norm[i]))}
  for(let j=0;j<4;j++){
    const top=9+j*H,col=cols[j],f=[v=>v/6,v=>(log(v)-low)/(high-low),v=>v/180,v=>+!!v][j]
    const Y=v=>top+H-8-(H-16)*f(v)
    label(c,9,top+H*.5-8,names[j],col,w<490?11:13,'left')
    label(c,9,top+H*.5+9,values[j],ice,w<490?10:11,'left')
    line(c,l,top+H,r,top+H)
    if(j===1||j===2){
      const y=Y(j===1?p.floor:p.turn)
      line(c,l,y,r,y,pink,1,[4,4])
    }
    if(j===3){
      const dx=Math.max(.8,X(lo+1)-X(lo))
      c.fillStyle=col+'7a'
      for(let i=lo;i<=hi;i++)if(s.cause[i])c.fillRect(X(i)-dx*.42,top+9,dx*.84,H-18)
    }else dataLine(c,X,Y,[s.stage,s.norm,s.turn][j],lo,hi,col)
  }
  for(const [i,col] of [[s.on,gold],[s.end,mint],[at,cream]])if(i>=lo&&i<=hi)line(c,X(i),7,X(i),h-25,col,1.2)
  return pick
}
export function trace(el,series,at,lo,hi,key,guide,stop,refined){
  const {c,w,h}=setup(el),l=55,r=w-16,b=h-25
  const {X,pick}=axis(c,w,h,lo,hi,l,r,refined?i=>fmt(i*refined.dt/refined.sub,5):undefined)
  const log=key==='norm',value=v=>log?Math.log10(Math.max(v,1e-20)):v
  let min=key==='delta'?-18:log?Infinity:0,max=key==='delta'?18:log?-Infinity:1
  for(const [a] of series)for(let i=lo;i<=hi;i++)if(Number.isFinite(a[i])){
    const v=value(a[i]);min=Math.min(min,v);max=Math.max(max,v)
  }
  for(const v of guide){max=Math.max(max,value(v));min=Math.min(min,value(v))}
  if(!Number.isFinite(max)){max=1;min=0}
  if(max===min)max+=1
  const Y=v=>b-6-(b-21)*(value(v)-min)/(max-min)
  for(let k=0;k<=4;k++){
    const y=b-6-(b-21)*k/4
    line(c,l,y,r,y,'#213649');label(c,l-6,y,fmt(min+(max-min)*k/4,2),quiet,10,'right')
  }
  if(stop&&stop<=hi){
    const x=X(Math.max(stop,lo))
    c.fillStyle='#fc739816';c.fillRect(x,8,r-x,b-8)
    line(c,x,7,x,b,pink,1,[3,4])
  }
  if(refined){
    c.fillStyle='#66efce12';c.fillRect(l,Y(15),r-l,Y(-15)-Y(15))
    const length=hi-lo
    if(length<=24*refined.sub){
      for(let i=lo;i<=hi;i+=refined.sub){
        const x=X(i)
        line(c,x,11,x,b,'#acc9e34a',1,[2,3])
        if(Number.isFinite(refined.fine[i]))circle(c,x,Y(refined.fine[i]),3.8,cream,true)
      }
    }
    for(const [t,col] of [[refined.firstFine,pink],[refined.fineReturn,blue]]){
      const p=t*refined.sub
      if(t>=0&&p>=lo&&p<=hi){
        line(c,X(p),10,X(p),b,col,1.35,[3,3])
        circle(c,X(p),Y(refined.fine[p]),4.1,col,true)
      }
    }
  }
  for(const v of guide)line(c,l,Y(v),r,Y(v),gold,1.1,[4,4])
  for(const [a,col] of series){
    dataLine(c,X,Y,a,lo,hi,col,1.6,false,key==='delta')
    if(Number.isFinite(a[at]))circle(c,X(at),Y(a[at]),3.8,col,true)
  }
  line(c,X(at),6,X(at),b,ice)
  return pick
}

function box(c,x,y,scale,view,world,i,trail){
  const j=i*18,{path:a}=world,cs=Math.cos(view.az),sn=Math.sin(view.az),ce=Math.cos(view.el),se=Math.sin(view.el)
  function point(u,v,z){
    const h=sn*u+cs*v
    return [x+scale*(cs*u-sn*v),y+scale*(se*h-ce*z)]
  }
  const pos=k=>point(a[k],a[k+1],a[k+2])
  for(let k=0;k<8;k++){
    const p=[k&1?1:-1,k&2?1:-1,k&4?1:-1]
    for(let u=0;u<3;u++)if(p[u]<0){
      const q=p.slice();q[u]=1
      line(c,...point(...p),...point(...q),u<2&&k<4?'#47647e':'#36516a',1.15)
    }
  }
  for(let u=-.75;u<1;u+=.25){
    line(c,...point(-1,u,-1),...point(1,u,-1),'#203c51')
    line(c,...point(u,-1,-1),...point(u,1,-1),'#203c51')
  }
  for(let b=0;b<3;b++){
    const color=colors[b],k=j+b*6
    if(Math.max(Math.abs(a[k]),Math.abs(a[k+1]),Math.abs(a[k+2]))>1)continue
    for(let lag=Math.min(i-1,trail);lag>0;lag--){
      const p=k-lag*18
      if(world.extent[i-lag]>1||world.extent[i-lag+1]>1)continue
      c.globalAlpha=.85*(1-lag/(trail+1));line(c,...pos(p),...pos(p+18),color,1.45)
    }
    c.globalAlpha=1
    const [u,v]=pos(k)
    const size=.35/(Math.hypot(a[k+3],a[k+4],a[k+5])||1)
    arrow(c,u,v,...point(a[k]+size*a[k+3],a[k+1]+size*a[k+4],a[k+2]+size*a[k+5]),color,1.6)
    c.save();c.shadowBlur=12;c.shadowColor=color;circle(c,u,v,5,color,true);c.restore()
    circle(c,u,v,2,cream,true);label(c,u+10,v-9,'ABC'[b],color,11)
  }
}
export function pair(el,d,i,camera,trail){
  const {c,w,h}=setup(el),r=Math.max(1,Math.min(w*.133,(h-64)/3.5))
  line(c,w/2,10,w/2,h-10)
  d.worlds.forEach((world,index)=>{
    const x=w*(index?.75:.25),escaped=world.exit&&i>=world.exit
    label(c,x,19,index?'GRAVITY  '+(d.s.on&&i>=d.s.on?'ON':'WAITING'):'FREE',index?gold:mint,w<500?11:13)
    box(c,x,h*.49,r,camera,world,i,trail)
    label(c,x,h-18,escaped?'OUTSIDE  ·  '+fmt(world.extent[i],2):'max |x|  '+fmt(world.extent[i]),escaped?pink:quiet,w<500?10:12)
  })
}
export function response(el,g,metric,lag){
  const {c,w,h}=setup(el),L=45,R=w-13,n=w<460?6:11,dx=(R-L)/n,B=h-52,top=40
  const start=Math.min(g.length-n,Math.max(0,lag-Math.floor(n/2)))
  for(const k of [0,.5,1]){
    const y=B-k*(B-top)
    label(c,L-6,y,100*k+'%',quiet,10,'right');line(c,L,y,R,y)
  }
  label(c,9,13,'Lag',quiet,10,'left')
  label(c,8,h-16,'n',ice,11,'left')
  for(let j=0;j<n;j++){
    const k=j+start,v=g[k],x=L+dx*(j+.5),m=denom(v,metric)
    if(lag===k){c.fillStyle='#6cddce12';c.fillRect(x-dx*.49,1,dx*.98,h)}
    label(c,x,14,k,lag===k?mint:ice,12)
    label(c,x,h-16,v.n,v.n?ice:quiet,11)
    if(!m){
      for(let s=top;s<B-8;s+=12)line(c,x-dx*.25,s+7,x+dx*.25,s,'#2a4156')
      label(c,x,B+14,'—',quiet)
      continue
    }
    const length=(B-top)*v[metric]/m
    c.fillStyle=k===0?gold:mint;c.fillRect(x-dx*.31,B-length,dx*.62,length)
    label(c,x,B+14,pct(v[metric],m),k===0?gold:mint,dx<50?9:11)
  }
  return x=>Math.max(start,Math.min(start+n-1,start+Math.floor((x-L)/dx)))
}
export function retention(el,study,trial,index){
  const {c,w,h}=setup(el),narrow=w<540,mid=w*.48
  const r=Math.max(5,Math.min(w*.181,(h-50)*.38)),m=measure(trial.path,index*18,trial.q)
  dial(c,mid*.5,h*.51,r,trial.q,m,'pair')
  line(c,mid,10,mid,h-10)
  const x=mid+11,end=w-12,row=(h-32)/study.trials.length,fs=Math.min(12,Math.max(9,row*.69),narrow?10:13)
  label(c,x,12,narrow?'Sub':'Substeps',quiet,fs,'left')
  label(c,mid+(w-mid)*.51,12,narrow?'Loss Δt':'Fine loss · Δt',quiet,fs)
  label(c,end,12,narrow?'Miss':'Miss step',quiet,fs,'right')
  study.trials.forEach((r,j)=>{
    const y=27+row*(j+.5),col=trial===r?mint:ice
    if(trial===r){c.fillStyle='#5be2cd1b';c.fillRect(mid+4,y-row*.5,end-mid+4,row)}
    label(c,x,y,'×'+r.sub,col,fs,'left')
    label(c,mid+(w-mid)*.51,y,r.firstFine<0?'—':r.firstFine===0?'No match':fmt(r.firstFine*r.dt,6),r.firstFine===0?pink:col,fs)
    label(c,end,y,r.loss<0?'—':r.loss,col,fs,'right')
  })
  return (x0,y)=>x0>mid&&y>=27?Math.min(study.trials.length-1,Math.floor((y-27)/row)):null
}
