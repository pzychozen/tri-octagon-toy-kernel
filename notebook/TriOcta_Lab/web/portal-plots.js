import {setup,mint,gold,blue,grey,pink,white} from './seed-plots.js'
import {target,axes,axisLabels,springs} from './portal-math.js'
import {references} from './portal.js'
const tau=2*Math.PI,{abs,max,min,round,cos,sin}=Math
const slate='#293f55',muted='#182838'
const number=x=>x===0?'0':abs(x)<.001?x.toExponential(1):Number(x.toPrecision(3)).toString()
const degrees=t=>(t*360/tau).toFixed(1)+'°'
function box(c,x,y,w,h,color,border=null,r=6){
  c.beginPath();c.roundRect(x,y,w,h,min(r,w/2,h/2));c.fillStyle=color;c.fill()
  if(border){c.strokeStyle=border;c.lineWidth=1.4;c.stroke()}
}
function dial(d,x,y,r,angle,angles,idx,color){
  const {c,text,spot,line,small}=d
  const bg=c.createRadialGradient(x,y,0,x,y,r*1.12)
  bg.addColorStop(0,'#0b1727');bg.addColorStop(.8,color+'14');bg.addColorStop(1,color+'02')
  spot(x,y,r*1.1,bg)
  for(const f of [.35,.67,.9,1.06])spot(x,y,r*f,f===.9?color+'90':slate,false)
  const polar=(a,k)=>[x+r*k*cos(a),y-r*k*sin(a)]
  for(let j=0;j<48;j++){
    const a=tau*j/48,major=j%4===0
    line(...polar(a,major?.89:.94),...polar(a,1),major?color:'#4a6274',major?1.7:1)
  }
  for(let j=0;j<3;j++)line(...polar(tau*j/3,.66),...polar(tau*(j+1)/3,.66),color+'33',1)
  line(...polar(0,-.87),...polar(0,.87),slate)
  line(...polar(tau/4,-.87),...polar(tau/4,.87),slate)
  spot(...polar(tau*idx/12,1.06),4,color)
  spot(...polar(tau*idx/12,1.06),6.5,color+'66',false)
  c.shadowColor=color;c.shadowBlur=10
  line(x,y,...polar(angle,.83),color,2.4)
  for(let j=0;j<3;j++)spot(...polar(angles[j],.4+.2*j),3.2,white)
  c.shadowBlur=0;spot(x,y,4,color)
  text(x,y+r*.38,degrees(angle),white,small?10:13)
}
function clocks(d,data,pos,p){
  const {c,w,h,text,line,spot,small}=d,r=data.rows[pos],coords=data.detail.rows[pos]
  const cy=(h-49)/2,radius=min(.165*w,(h-118)/2.22),left=.245*w,right=w-left
  const isOff=!p.alpha&&!p.mk
  for(let k=0;k<2;k++){
    const x=k?right:left,col=k?gold:mint
    const a=[0,1,2].map(j=>Math.atan2(coords[k*6+j+4],coords[k*6+j+1]))
    text(x,cy-radius*1.1-17,(k?'B':'A')+'   J '+(r[1+k]>=0?'+':'')+r[1+k].toFixed(4),col,small?11:13)
    dial(d,x,cy,radius,r[16+k],a,r[25],col)
    text(x,cy+radius*1.08+16,'h '+r[3+k].toFixed(5),col,small?10:12)
  }
  const mid=w/2, gap=right-radius*1.13-mid, q=min(18,gap*.54)
  for(let k=0;k<2;k++){
    const side=k?1:-1,col=k?gold:mint
    line(mid+side*q,cy,mid+side*gap,cy,isOff?slate:col,1.5,[4,3])
  }
  const coil=isOff?grey:blue
  for(let j=0;j<3;j++)spot(mid,cy,q*(1+.2*j),coil+(j?'40':'9a'),false)
  const sides=r[7]
  if(sides===1)spot(mid,cy,3,coil)
  if(sides>=2)d.curve(Array.from({length:sides+1},(_,i)=>[mid+q*.8*sin(tau*i/sides),cy-q*.8*cos(tau*i/sides)]),coil,1.5)
  text(mid,cy-q-19,'s'+r[7],white,small?11:14)
  text(mid,cy+q+19,isOff?'OFF':small?'Gate':'pA·pB '+(r[10]*r[11]).toFixed(4),isOff?grey:blue,11)
  const width=max(.32,abs(r[3]-target)*1.12,abs(r[4]-target)*1.12)
  const X=v=>mid+(w*.43)*(v-target)/width,y=h-29
  box(c,X(target-.3),y-3,.6/width*w*.43,6,muted)
  line(.07*w,y,.93*w,y,'#567087')
  for(let j=-12;j<=12;j++)line(mid+w*.43*j/12,y-3,mid+w*.43*j/12,y+3,j?slate:white)
  for(let j=0;j<2;j++)spot(X(r[3+j]),y,4.5,j?gold:mint)
  text(mid,h-10,'ln φ  '+target.toFixed(4),grey,11)
  text(.07*w,h-10,number(target-width),grey,10,'left');text(.93*w,h-10,number(target+width),grey,10,'right')
}
function linePanel(d,rows,pos,series,title,band=false){
  const {c,text,spot,line,curve,w,h,small}=d
  const l=small?55:76,r=w-24,t=50,b=h-35
  const X=i=>l+(r-l)*i/(rows.length-1)
  let low=0,high=0
  for(const row of rows)for(const [key] of series){low=min(low,row[key]);high=max(high,row[key])}
  if(band){low=min(low,target-.3);high=max(high,target+.3)}
  const pad=(high-low||1)*.1
  low-=pad;high+=pad
  const Y=n=>b-(n-low)/(high-low)*(b-t)
  text(l,23,title,white,small?11:13,'left')
  series.forEach(([,label,color],j)=>text(r-j*65,23,label,color,12,'right'))
  if(band){
    c.fillStyle='#5be2cd10';c.fillRect(l,Y(target+.3),r-l,Y(target-.3)-Y(target+.3))
    line(l,Y(target),r,Y(target),grey,1,[5,5])
  }
  for(let i=0;i<=4;i++){
    const v=low+(high-low)*i/4
    line(l,Y(v),r,Y(v),slate);text(l-6,Y(v),number(v),grey,10,'right')
    const tick=round((rows.length-1)*i/4)
    text(X(tick),b+16,tick,grey,11)
  }
  line(X(pos),t,X(pos),b,white,1,[3,4])
  for(const [key,,color] of series){
    curve(rows.map((a,i)=>[X(i),Y(a[key])]),color,1.65);spot(X(pos),Y(rows[pos][key]),4,color)
  }
  return x=>round((x-l)/(r-l)*(rows.length-1))
}
function map(d,data,pos,v,p){
  const {c,w,h,text,spot,small}=d
  const l=small?47:70,r=w-(small?10:27),t=43,b=h-47,dx=(r-l)/7,dy=(b-t)/5
  const label=['Regime','Center energy','Mean offset','Correlation'][v]
  text(l,19,axisLabels[p.slice],white,12,'left')
  text(r,19,v===0?'Stable  /  Escape':label,grey,12,'right')
  if(!v){spot(r-136,19,4,mint);spot(r-57,19,4,gold)}
  axes[p.slice].forEach((n,y)=>text(l-10,b-(y+.5)*dy,n.toFixed(2),grey,11,'right'))
  springs.forEach((n,x)=>text(l+(x+.5)*dx,b+11,n.toFixed(2),grey,small?10:11))
  text((l+r)/2,h-12,'Throat spring',grey,11)
  data.cells.forEach((s,i)=>{
    const x=l+s.x*dx,y=b-(s.y+1)*dy,sel=i===pos
    const hue=[s.regime==='STABLE'?mint:gold,mint,blue,s.fallback?gold:blue][v]
    const weight=[.23,.07+.62*s.energy/3.7,.08+.65*min(1,Math.log1p(s.drift*20)/3),.24][v]
    const value=[s.regime==='STABLE'?(small?'✓':'Stable'):(small?'×':'Escape'),s.energy.toFixed(2),number(s.drift),s.fallback?'−1*':'−1'][v]
    box(c,x+2,y+2,dx-4,dy-4,hue+round(weight*255).toString(16).padStart(2,'0'),sel?white:hue+'45',5)
    if(data.rows[i][1]>1)spot(x+10,y+10,3,white,false)
    if(s.fallback&&v!==3)text(x+dx-9,y+11,'*',gold,14)
    text(x+dx*.5,y+dy*.53,value,sel||v===1||v===2?white:hue,small?10:12)
  })
  return (x,y)=>x>=l&&x<r&&y>t&&y<=b?7*Math.floor((b-y)/dy)+Math.floor((x-l)/dx):null
}

function phase(d,data,pos,v,p){
 const {c,w,h,text,spot,line,curve,small}=d,r=data.rows[pos]
 if(v===1){
   const cx=w*.5,step=h/4
   text(cx,20,'A  →  B    /    next update',white,13)
   ;['Density into gain','Proximity into gain','Proximity into spring'].forEach((label,j)=>{
     const color=[mint,blue,gold][j],y=(j+1)*step,k=11+j
     text(19,y-11,label,white,small?10:12,'left')
     text(w-19,y-11,number(r[k]),color,12,'right')
     const bound=max(1e-15,...data.rows.map(row=>abs(row[k])))
     line(20,y+11,w-20,y+11,slate,3)
     const a=cx+(w/2-23)*r[k]/bound
     line(cx,y+11,a,y+11,color,4);spot(a,y+11,4,color);line(cx,y+3,cx,y+19,white)
   })
   text(cx,h-15,'Each path is scaled to its own peak',grey,11)
   return
 }
 if(v===2){
   const l=small?87:120,b=w-17
   ;['Δ norm','Δ shell','Δ memory'].forEach((label,i)=>{
     const color=[mint,gold,blue][i],y=(i+.5)*h/3
     text(12,y-10,label,white,small?10:12,'left');text(12,y+9,number(r[i+1]),color,11,'left')
     const bound=max(1e-15,...data.rows.map(row=>abs(row[i+1])))
     line(l,y,b,y,slate)
     curve(data.rows.map((row,k)=>[l+(b-l)*k/(data.rows.length-1),y-row[i+1]/bound*h*.12]),color,1.6)
     line(l+(b-l)*pos/(data.rows.length-1),y-h*.145,l+(b-l)*pos/(data.rows.length-1),y+h*.145,grey,1,[3,3])
   })
   return x=>round((x-l)/(b-l)*(data.rows.length-1))
 }
 const cx=small?w/2:w*.255,cy=small?h*.28:h*.5,R=small?min(w*.24,h*.187):min(w*.185,h*.34)
 const xy=(a,f=1)=>[cx+R*f*cos(a),cy-R*f*sin(a)]
 for(const f of [.5,1])spot(cx,cy,R*f,slate,false)
 line(cx-R*1.13,cy,cx+R*1.13,cy,slate);line(cx,cy-R*1.13,cx,cy+R*1.13,slate)
 for(let i=0;i<24;i++)line(...xy(tau*i/24,.94),...xy(tau*i/24,1),grey)
 line(...xy(r[15]),...xy(Math.PI-r[15]),mint,1,[3,4])
 spot(...xy(Math.PI-r[15]),5,mint,false)
 for(const [k,col] of [[15,mint],[16,gold]]){
   line(cx,cy,...xy(r[k]),col,2);spot(...xy(r[k]),4,col)
 }
 spot(cx,cy,3,white)
 text(cx,cy-R-16,'A  ·  '+degrees(r[15])+' → '+degrees(r[16]),white,small?11:13)
 if(!small)text(cx,cy+R+25,'○  Equal J under reflection',mint,11)
 const x=small?18:w*.52,W=w-x-18,base=small?h*.555:h*.12,step=small?h*.108:h*.215
 const items=[['Δ signed product A',8,mint],['Δ proximity A',9,blue],['Δ norm B',1,gold],['Δ memory B',3,pink]]
 items.forEach(([label,k,col],j)=>{
   const y=base+j*step,peak=max(1e-15,...data.rows.map(s=>abs(s[k])))
   text(x,y,label,white,small?11:12,'left');text(x+W,y,number(r[k]),col,12,'right')
   const yy=y+step*.41
   line(x,yy,x+W,yy,slate)
   curve(data.rows.map((a,i)=>[x+W*i/(data.rows.length-1),yy-a[k]/peak*step*.24]),col,1.6)
   spot(x+W*pos/(data.rows.length-1),yy-r[k]/peak*step*.24,3.3,col)
 })
 return a=>a>=x?round((a-x)/W*(data.rows.length-1)):null
}
function memory(d,data,pos,v,p){
 const {c,w,h,small,text,spot,line,curve}=d
 const r=data.rows[pos]
 if(v===0){
   const cols=small?[0,64,128,256,512]:data.replay?[0,4,16,32,64,128,256,512,1024]:[0,4,16,32,64,128,256,512]
   if(!cols.includes(pos))cols.push(pos)
   cols.sort((a,b)=>a-b)
   const ids=[0,1,2,3,4,5].filter(i=>i!==1||!data.replay)
   const l=small?83:142,t=59,b=h-35,dx=(w-l-12)/cols.length,dy=(b-t)/ids.length
   text(15,16,'Correct signs  /  '+data.N,white,12,'left');text(w-16,16,'Lag '+pos,mint,12,'right')
   text(15,t-15,'Ticks',grey,11,'left')
   cols.forEach((n,i)=>text(l+(i+.5)*dx,t-15,n,pos===n?white:grey,small?10:12))
   ids.forEach((k,j)=>{
     const y=t+j*dy
     text(15,y+dy*.5,small?['Frozen','Copy','Twin','Norm','Shell','Ratio'][k]:references[k],p.reading===k?white:grey,small?11:12,'left')
     cols.forEach((n,i)=>{
       const x=l+i*dx,hits=data.rows[n][12+k],blank=data.rows[n][18+k]
       const col=blank===data.N?muted:hits===data.N?'#116a61':hits===0?'#733448':hits<=data.N/2?'#624535':'#255579'
       box(c,x+2,y+2,dx-4,dy-4,col,n===pos?(k===p.reading?white:mint):null,4)
       text(x+dx/2,y+dy/2,blank===data.N?'—':hits,blank===data.N?grey:white,small?11:13)
     })
   })
   text(w/2,h-14,small?'—  Unresolved  ·  Pink 0  None correct':'—  All unresolved      Pink 0  No correct signs      Green  All correct',grey,small?10:11)
   return (x,y)=>y>30&&y<b?cols[Math.floor((x-l)/dx)]:null
 }
 if(v===1){
   const l=small?62:82,b=h-34,t=49,X=k=>l+(w-l-20)*k/data.tail
   const bound=max(p.floor*2,...data.rows.map(a=>max(a[9],a[11],-a[8],-a[10])))
   const scale=z=>Math.asinh(z/p.floor)/Math.asinh(bound/p.floor)
   const Y=z=>(t+b)/2-scale(z)*(b-t)*.48
   text(l,21,'+ turn',mint,12,'left');text(l+75,21,'− turn',gold,12,'left')
   text(w-18,21,'asinh(Δ / floor)',grey,small?10:11,'right')
   for(const z of [-bound,-p.floor,0,p.floor,bound]){
     line(l,Y(z),w-20,Y(z),abs(z)===p.floor?grey:slate,1,z?[3,4]:[])
     if(abs(z)!==p.floor||Y(0)-Y(p.floor)>14)text(l-6,Y(z),number(z),grey,10,'right')
   }
   for(let i=0;i<5;i++)text(X(i*data.tail/4),b+17,i*data.tail/4,grey,11)
   line(X(pos),t,X(pos),b,white)
   for(const [k,col] of [[6,mint],[7,gold]]){
     curve(data.rows.map(a=>[X(a[0]),Y(a[k])]),col,2)
     spot(X(pos),Y(r[k]),4,col)
   }
   return x=>round((x-l)/(w-l-20)*data.tail)
 }
 const cols=small?16:32,lines=Math.ceil(data.N/cols),dx=(w-32)/cols,dy=min(48,(h-90)/lines)
 text(20,23,r[1]+' correct',mint,12,'left')
 text(w/2,23,r[2]+' unresolved',gold,12)
 text(w-20,23,r[3]+' wrong',pink,12,'right')
 data.trials.forEach(({info,values},i)=>{
   const v=values[p.reading][pos],y=h/2+(Math.floor(i/cols)-(lines-1)*.5)*dy
   const sign=Math.sign(v)*(p.reading<3?1:-1),col=abs(v)<=p.floor?gold:sign===info[3]?mint:pink
   const x=16+(i%cols+.5)*dx
   spot(x,y,min(dx,dy)*.38,col+'25')
   text(x,y,info[3]>0?'+':'−',col,min(16,dx*.8))
 })
 text(w/2,h-19,'Symbols show the assigned turn on A',grey,11)
}
function clocksGrid(d,data,pos,v,p){
  const {c,w,h,text,small}=d
  const l=small?47:72,t=55,b=h-35,dx=(w-l-15)/4,dy=(b-t)/4
  text((l+w)/2,15,'Age of B’s snapshot  /  ticks',white,12)
  text(l/2,t-13,'W',grey,12)
  for(let j=0;j<4;j++){
    text(l+(j+.5)*dx,t-14,j+1,white,13)
    text(l/2,t+(j+.5)*dy,p.base+j,white,13)
  }
  for(const [i,r] of data.rows.entries()){
    const x=l+(i%4)*dx,y=t+Math.floor(i/4)*dy,m=r[5+v]
    const label=v===2?r[9]+' / 96':m===0?'0':m.toExponential(small?1:2)
    const color=v===2?(r[9]===96?'#125752':muted):r[7]===48?'#134d4d':muted
    box(c,x+3,y+3,dx-6,dy-6,color,r[4]?mint:slate)
    if(i===pos)box(c,x+7,y+7,dx-14,dy-14,'#ffffff08',white,4)
    text(x+dx/2,y+dy*.5-(small?0:8),label,r[4]?mint:white,small?11:15)
    if(!small)text(x+dx/2,y+dy*.5+11,'gap '+r[3]+(r[8]?' · tie':''),grey,11)
  }
  text(w/2,h-15,'W + age ≡ 0  (mod 4)    ·    '+data.wins+' / 192',mint,12)
  return (x,y)=>x>=l&&x<l+dx*4&&y>=t&&y<b?Math.floor((x-l)/dx)+4*Math.floor((y-t)/dy):null
}
function resetChart(d,data,pos,v,p){
  const {text,w,h,small,line,curve,spot}=d,l=small?57:77,r=w-20,t=50,b=h-34
  const colors=[mint,gold,blue,pink],names=['Intact','Once','Repeated','Both']
  const signed=v===1,keys=signed?[13+p.branch,17+p.branch]:v===2?[9,10,11,12]:[1,2,3,4]
  const scale=a=>v?Math.asinh(a/p.floor):a
  const cap=v?scale(max(p.floor*2,...data.rows.flatMap(row=>keys.map(k=>abs(row[k]))))):96
  const X=i=>l+(r-l)*i/256,Y=a=>b-(b-t)*(scale(a)/cap+(signed?1:0))/(signed?2:1)
  const title=signed?[names[p.branch]+'  + turn',names[p.branch]+'  − turn']:names
  const inks=signed?[mint,gold]:colors
  title.forEach((name,j)=>text(l+(j+.5)*(r-l)/keys.length,19,name,inks[j],small?10:12))
  const ticks=v?(signed?[-cap,-scale(p.floor),0,scale(p.floor),cap]:[0,scale(p.floor),cap]):[0,24,48,72,96]
  for(const tick of ticks){
    const a=v?Math.sinh(tick)*p.floor:tick,y=Y(a),threshold=v&&abs(tick)===scale(p.floor)
    line(l,y,r,y,threshold?grey:slate,1,threshold?[4,3]:[])
    if(!threshold||abs(y-Y(0))>=12)text(l-7,y,number(a),grey,10,'right')
  }
  for(const i of [0,64,128,192,256])text(X(i),b+16,i,grey,11)
  line(X(pos),t,X(pos),b,white,1,[3,4])
  keys.forEach((k,j)=>{
    curve(data.rows.map((row,i)=>[X(i),Y(row[k])]),inks[j],j===1?2.5:1.6)
    spot(X(pos),Y(data.rows[pos][k]),3.5,inks[j])
  })
  return x=>round((x-l)*256/(r-l))
}
function carrierMap(d,data,pos,p){
  const {text,w,h,small}=d,l=small?66:121,t=small?43:54,dx=(w-l-12)/4,dy=(h-t-39)/4
  const cols=small?['None','Norm','Ratios','Both']:['None','Total norm','Ratios','Both']
  const rows=small?['None','Common','Relative','Both']:['None','Common','Relative','Both']
  text(l+2*dx,12,'Magnitudes from B',white,small?11:13)
  text(l-9,t-14,'Phases',white,small?10:12,'right')
  cols.forEach((a,i)=>text(l+dx*(i+.5),t-14,a,grey,small?10:12))
  rows.forEach((a,i)=>text(l-9,t+dy*(i+.5),a,grey,small?10:12,'right'))
  for(let k=0;k<16;k++){
    const x=l+dx*(k%4),y=t+dy*Math.floor(k/4),[m,ok,opp]=data.map[pos][k]
    const active=k===p.mask,ink=ok&&opp?blue:ok?mint:opp?gold:grey
    box(d.c,x+2,y+2,dx-4,dy-4,ink+(active?'36':ok||opp?'1d':'0a'),active?white:ink+'4a')
    const show=!small&&dy>52
    const val=small&&m?m.toExponential(0):number(m)
    text(x+dx/2,y+dy/2-(show?8:0),val,active?white:ink,small?10:dx>135?15:12)
    if(show)text(x+dx/2,y+dy/2+10,ok&&opp?'Mixed':ok?ok+' same':opp?opp+' opposite':'Unresolved',ink,10)
  }
  const labels=['Same sign','Opposite','Unresolved']
  labels.forEach((a,i)=>{
    const x=(i+.5)*w/3,col=[mint,gold,grey][i]
    d.spot(x-(small?33:40),h-17,3,col)
    text(x+5,h-17,a,col,small?10:12)
  })
  return (x,y)=>x>=l&&x<l+dx*4&&y>=t&&y<t+dy*4?{mask:Math.floor((x-l)/dx)+4*Math.floor((y-t)/dy)}:null
}
function ratioDots(d,data){
  const {w,h,c,text,line,spot,small}=d
  const edge=small?31:59,ys=[h*.34,h*.68],colors=[mint,gold]
  const bound=max(2e-9,...data.trials.map(a=>abs(a.info[6])))*1.08
  const X=x=>w/2+(w/2-edge)*x/bound
  c.fillStyle='#92afff1a';c.fillRect(X(-1e-9),36,X(1e-9)-X(-1e-9),h-81)
  line(w/2,36,w/2,h-45,blue,1,[4,4])
  text(w/2,16,'Δ ln(r₂ / r₀)   ·   before → cut',white,small?11:13)
  for(let i=0;i<2;i++){
    const group=data.trials.filter(a=>a.info[5]===(i?-1:1)),y=ys[i]
    const count=group.filter(a=>-a.info[5]*a.info[6]>1e-9).length
    text(edge,y-h*.112,(i?'−':'+')+' turn   '+count+' / '+group.length,colors[i],small?10:12,'left')
    line(edge,y,w-edge,y,slate)
    // Stack overlapping readings vertically without changing their measured x values.
    const dots=group.map(a=>X(a.info[6])).sort((a,b)=>a-b)
    let size=small?1.9:2.6,stack
    do{
      const ends=[]
      stack=dots.map(x=>{
        let j=ends.findIndex(z=>x-z>2.3*size)
        if(j<0)j=ends.length
        ends[j]=x
        return [x,Math.ceil(j/2)*(j%2?-1:1)]
      })
      if(ends.length*size*2.3<h*.175)break
      size*=.9
    }while(size>.85)
    for(const [x,j] of stack)spot(x,y+j*size*2.3,size,colors[i]+'cf')
  }
  for(let i=-2;i<=2;i++)text(X(i*bound/2),h-23,number(i*bound/2),grey,small?10:11)
}
function carrierRange(d,data,pos,m){
  const {w,h,c,text,line,spot,curve,small}=d,l=small?58:75,r=w-19,t=42,b=h-33
  const ranges=data.rows.map((a,i)=>{
    const y=data.trials.map(q=>q.info[5]*q.values[m][i])
    return [min(...y),max(...y)]
  })
  const lo=min(0,...ranges.map(a=>a[0])),hi=max(0,...ranges.map(a=>a[1]))
  const X=i=>l+(r-l)*i/256,Y=v=>b-(v-lo)/(hi-lo||1)*(b-t)
  text(l,16,hi===lo?'No memory difference':'Signed ΔM  ·  median and range',white,small?11:13,'left')
  for(let j=0;j<=4;j++){
    const v=lo+(hi-lo)*j/4
    if(hi!==lo||!j){line(l,Y(v),r,Y(v),slate);text(l-6,Y(v),number(v),grey,10,'right')}
    text(X(64*j),b+16,j*64,grey,10)
  }
  c.beginPath();ranges.forEach((a,i)=>c.lineTo(X(i),Y(a[0])))
  for(let i=256;i>=0;i--)c.lineTo(X(i),Y(ranges[i][1]))
  c.closePath();c.fillStyle=mint+'20';c.fill()
  curve(data.rows.map(a=>[X(a[0]),Y(a[1])]),mint,2)
  line(X(pos),t,X(pos),b,white,1,[4,4]);spot(X(pos),Y(data.rows[pos][1]),4,white)
  return x=>round((x-l)*256/(r-l))
}
function peakZoom(d,data,pos,counts){
  const {w,h,c,small,line,text,curve,spot}=d
  const inks=[mint,gold,blue],labels=['Original','Swapped','Gap']
  const ticks=data.timing.map(a=>a.t)
  const first=max(0,min(...ticks)-5),last=min(256,max(...ticks)+5)
  const l=small?75:124,r=w-(small?16:36),t=33,b=h-28,dy=(b-t)/3
  const X=j=>l+(r-l)*(j-first)/(last-first)
  const samples=data.rows.slice(first,last+1)
  const divide=(k,row)=>abs(row[1+k])/(data.timing[k].height||1)
  const low=counts?0:Math.floor(1000*min(.999,...samples.flatMap(a=>ticks.map((_,k)=>divide(k,a)))))/1000
  const spacing=small?max(2,Math.ceil((last-first)/7)):max(1,Math.ceil((last-first)/18))
  const unit=counts?'Trials at peak':'Peak detail'
  text(11,13,unit,white,small?10:12,'left')
  text(r,13,counts?'0 – '+data.N+' votes':(low*100).toFixed(1)+' – 100% of each peak',grey,small?10:12,'right')
  for(let j=first;j<=last;j+=spacing){
    line(X(j),t,X(j),b,slate,1,[2,4])
    text(X(j),b+14,j,j===pos?white:grey,small?10:11)
  }
  if(pos>=first&&pos<=last){
    const bw=(r-l)/(last-first)
    c.fillStyle='#d8ecff0c';c.fillRect(X(pos)-bw*.44,t,bw*.88,b-t)
    line(X(pos),t,X(pos),b,white,1,[4,4])
  }
  ticks.forEach((tick,k)=>{
    const top=t+k*dy+6,bot=t+(k+1)*dy-8,col=inks[k],mid=(top+bot)/2
    text(13,mid-9,labels[k],col,small?11:13,'left')
    text(13,mid+10,'#'+tick,white,small?13:17,'left')
    line(l,bot,r,bot,slate)
    const points=samples.map(a=>[X(a[0]),bot-(bot-top)*(counts?a[15+k]/data.N:(divide(k,a)-low)/(1-low))])
    if(counts){
      const dw=min(23,(r-l)/(last-first)*.6)
      points.forEach(([x,y],j)=>{
        if(y>=bot)return
        box(c,x-dw/2,y,dw,bot-y,col,null,2)
        const inside=bot-y>22
        text(x,inside?y+11:y-8,data.rows[first+j][15+k],inside?'#0b1624':col,small?9:10)
      })
    }else{
      c.beginPath();c.moveTo(l,bot);for(const [x,y] of points)c.lineTo(x,y)
      c.lineTo(r,bot);c.closePath()
      const grad=c.createLinearGradient(0,top,0,bot);grad.addColorStop(0,col+'30');grad.addColorStop(1,col+'03')
      c.fillStyle=grad;c.fill()
      curve(points,col,2)
      points.forEach(([x,y],j)=>{
        if(first+j===tick){spot(x,y,7,col+'55');spot(x,y,4,col);spot(x,y,2,white)}
        else spot(x,y,first+j===pos?3.4:2,first+j===pos?white:col)
      })
    }
  })
  return (x,y)=>x<l?ticks[min(2,max(0,Math.floor((y-t)/dy)))]:max(first,min(last,round(first+(x-l)*(last-first)/(r-l))))
}
export function portalPlot(canvas,view,data,pos,v,p){
 const d=setup(canvas)
 if(!d.w||!d.h)return
 if(view==='carrier-study'){
   if(!v)return carrierMap(d,data,pos,p)
   return v===1?carrierRange(d,data,pos,p.mask):ratioDots(d,data)
 }
 if(view==='channel-swap'){
   if(!v||v===3)return peakZoom(d,data,pos,v===3)
   if(v===4)return linePanel(d,data.rows,pos,[[8,'Twin',blue]],'Raw memory shift')
   return linePanel(d,data.rows,pos,[[v===1?1:4,'Original',mint],[v===1?2:5,'Swap',gold]],v===1?'Signed ΔM':'Signed ΔJ')
 }
 if(view==='portal'){
   if(!v)return clocks(d,data,pos,p)
   return v===1?linePanel(d,data.rows,pos,[[3,'A',mint],[4,'B',gold]],'Shell height',true):
     linePanel(d,data.rows,pos,[[1,'J A',mint],[2,'J B',gold]],'Signed product')
 }
 if(view==='stability')return map(d,data,pos,v,p)
 if(view==='phase-probe')return phase(d,data,pos,v,p)
 if(view==='clock-test')return clocksGrid(d,data,pos,v,p)
 if(view==='reset-test')return resetChart(d,data,pos,v,p)
 return memory(d,data,pos,v,p)
}
