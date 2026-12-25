export const mint='#5be2cd',gold='#ffb372',blue='#92afff',pink='#ff86a7',grey='#9cb1ca',white='#e4f1ff'
export const hues=[mint,gold,blue,pink,'#bb99fa','#8addff','#e8d86b','#d1ecf1']
const pi=Math.PI, tau=2*pi,grid='#294055'
const avg=a=>a.reduce((s,t)=>s+t,0)/a.length
export const fmt=(v,n=4)=>!Number.isFinite(v)?'—':v&&Math.abs(v)<10**(-n)?v.toExponential(2):v.toFixed(n)
export const pct=v=>fmt(v*100,1)+'%'
export function setup(el){
 const {width:w,height:h}=el.getBoundingClientRect(),r=window.devicePixelRatio||1
 el.width=Math.round(w*r);el.height=Math.round(h*r)
 const c=el.getContext('2d');c.scale(r,r)
 const text=(x,y,s,col=grey,size=12,align='center')=>{
   c.font=size+'px Consolas,monospace';c.textAlign=align;c.textBaseline='middle';c.fillStyle=col;c.fillText(s,x,y)
 }
 const line=(a,b,u,v,col=grid,t=1,d=[])=>{c.beginPath();c.setLineDash(d);c.strokeStyle=col;c.lineWidth=t;c.moveTo(a,b);c.lineTo(u,v);c.stroke();c.setLineDash([])}
 const spot=(x,y,r,col,fill=true)=>{c.beginPath();c.arc(x,y,r,0,tau);c.lineWidth=1;c.fillStyle=c.strokeStyle=col;fill?c.fill():c.stroke()}
 function curve(points,col,width=1.7){
   c.lineWidth=width;c.strokeStyle=col;c.beginPath()
   let prev=false
   for(const [x,y] of points){if(!isFinite(y)){prev=false;continue}if(prev)c.lineTo(x,y);else c.moveTo(x,y);prev=true}
   c.stroke()
 }
 return {c,w,h,text,line,spot,curve,small:w<500}
}
export function history(el,rows,series,i,mark){
 const {c,w,h,text,line,curve,spot,small}=setup(el)
 const l=57,r=w-21,top=14,bot=h-23
 let mn=Infinity,mx=-Infinity
 for(const d of rows)for(const [k] of series)if(Number.isFinite(d[k])){mn=Math.min(mn,d[k]);mx=Math.max(mx,d[k])}
 if(!isFinite(mn))return text(w/2,h/2,'No defined samples in this window')
 const pad=(mx-mn||Math.abs(mx)||1)*.08
 mn-=pad;mx+=pad
 const x=j=>l+(r-l)*j/Math.max(1,rows.length-1), y=v=>bot-(v-mn)*(bot-top)/(mx-mn)
 for(let k=0;k<=3;k++){
   const v=mn+k*(mx-mn)/3
   const label=Number(v.toPrecision(3)).toString()
   line(l,y(v),r,y(v));text(l-7,y(v),label.length>8?v.toExponential(1):label,grey,10,'right')
 }
 const ticks=Math.min(rows.length-1,small?3:6)
 for(let k=0;k<=ticks;k++){
   const j=Math.round((rows.length-1)*k/Math.max(ticks,1))
   text(x(j),h-9,rows[j][0],grey,11)
 }
 if(mark!=null){line(x(mark),top,x(mark),bot,gold,1,[4,4])}
 for(const [k,,color] of series)curve(rows.map((d,j)=>[x(j),d[k]==null?NaN:y(d[k])]),color,1.45)
 line(x(i),top,x(i),bot,'#bdcee8',1)
 for(const [k,,col] of series)if(rows[i][k]!=null)spot(x(i),y(rows[i][k]),3.4,col)
}
const deg=t=>t*pi/180
function polar(d,cx,cy,R,angles,command){
 const {text,spot,line,small}=d
 for(const r of [.5,1])spot(cx,cy,R*r,grid,false)
 for(let a=0;a<360;a+=30){
   const u=Math.cos(deg(a)),v=-Math.sin(deg(a))
   line(cx+.95*R*u,cy+.95*R*v,cx+1.05*R*u,cy+1.05*R*v,grey)
   if(a%90===0&&!small)text(cx+(R+17)*u,cy+(R+14)*v,a+'°',grey,10)
 }
 const tri=(angles,col,style)=>{
   const pts=angles.map(t=>[cx+R*Math.cos(t),cy-R*Math.sin(t)])
   pts.forEach(([x,y],j)=>{
    line(x,y,...pts[(j+1)%3],col+'70',1.4,style)
    line(cx,cy,x,y,col,2,style);spot(x,y,3.6,col)
   })
 }
 if(command)tri(command,gold,[5,5])
 tri(angles,mint,[]);spot(cx,cy,3,white)
}
function finger(d,data,i,mode){
 const {w,h,line,spot,text,curve,small}=d
 const a=data.angles[i],cmd=data.compare[i],p=data.rows[i]
 const cx=w*.24,cy=h*.5,R=Math.min(w*.177,h*.32)
 text(cx,18,cmd?'Heading comparison':'Input phases',white,small?11:13)
 polar(d,cx,cy,R,a,cmd)
 text(cx,h-17,'|H₃|  '+fmt(p[3],3),mint,13)
 const left=w*.5,right=w-22,mid=cy,amp=Math.min(h*.31,(right-left)*.45)
 line(w*.47,16,w*.47,h-16)
 if(mode===1){
   const x=(left+right)/2
   text(x,18,'Triple angle',white)
   spot(x,mid,amp,grid,false)
   for(let j=0;j<4;j++){
     const t=j*pi/2
     line(x,mid,x+amp*Math.cos(t+pi/4),mid-amp*Math.sin(t+pi/4),grid)
     text(x+(amp+10)*Math.cos(t),mid-(amp+10)*Math.sin(t),j,grey)
   }
   a.forEach((t,k)=>spot(x+amp*Math.cos(3*t),mid-amp*Math.sin(3*t),3.8,hues[k]))
   line(x,mid,x+p[1]*amp,mid-p[2]*amp,mint,2.5);spot(x+p[1]*amp,mid-p[2]*amp,5,mint)
   text(x,h-17,'Class '+(p[4]<0?'—':p[4]),mint)
   return
 }
 text((left+right)/2,18,small?'Rotation':'Fingerprint by rotation',white,small?11:13)
 const x=j=>left+(right-left)*j/360,y=v=>mid-v*h*.31/1.37
 for(let j=0;j<=360;j+=90){line(x(j),h*.18,x(j),h*.82);text(x(j),h*.85,j+'°',grey,10)}
 line(left,mid,right,mid)
 const series=Array.from({length:361},(_,j)=>{
  const t=deg(j)
  return [avg(a.map(v=>Math.sin(v+t)+.37*Math.cos(3*(v+t)))),.37*(p[1]*Math.cos(3*t)-p[2]*Math.sin(3*t))]
 })
 for(const j of [0,1])curve(series.map((s,k)=>[x(k),y(s[j])]),[grey,mint][j],j+1.2)
 for(const j of [0,120,240])spot(x(j),y(series[j][0]),4,gold)
 text(left,h-17,'Raw',grey,11,'left');text(right,h-17,'3-way mean',mint,11,'right')
}
function memory(d,data,i,mode){
 const {w,h,text,spot,line,small,curve,c}=d,frame=data.frames[i]
 if(mode===1||mode===2){
   const mat=mode===1?frame.confusion:frame.flow
   const size=Math.min((h-60)/3,(w-98)/3),x=w*.5-1.3*size,y=(h-3*size)*.5+10
   text(w/2,12,mode===1?'Predicted origin →':'Sending origin →',white)
   for(let j=0;j<3;j++){
     text(x+(j+.5)*size,y-11,'ABC'[j],hues[j])
     text(x-8,y+(j+.5)*size,(mode===1?'True ':'To ')+'ABC'[j],hues[j],12,'right')
     mat[j].forEach((v,k)=>{
       c.fillStyle='rgba(91,226,205,'+(.06+.64*Math.min(1,v/(mode===1?20:.1)))+')'
       c.fillRect(x+k*size+1,y+j*size+1,size-2,size-2)
       text(x+(k+.5)*size,y+(j+.5)*size,mode===1?v:pct(v),white,14)
     })
   }
   return
 }
 if(mode===6){
   const left=small?92:165,right=w-(small?65:110),top=54,step=(h-top-22)/3
   text(w/2,13,'Origin accuracy  ·  '+i,white)
   text(left,34,'Exchange',mint,11,'left');text(right,34,'Blocked',gold,11,'right')
   const chance=left+(right-left)/3
   line(chance,top-5,chance,h-24,grey,1,[3,4])
   text(chance,h-10,'33.3%',grey,10)
   frame.contact.forEach(([n,active,blocked],k)=>{
     const y=top+step*(k+.5)
     text(left-10,y-8,['No links','Below 50%','50% or more'][k],white,small?11:13,'right')
     text(left-10,y+10,'n = '+n,grey,11,'right')
     if(!n){text((left+right)/2,y,'Empty group',grey,11);return}
     for(const [j,value] of [active,blocked].entries()){
       const cy=y-9+18*j
       line(left,cy,right,cy,grid,8);line(left,cy,left+(right-left)*value/n,cy,hues[j],8)
       text(right+9,cy,pct(value/n),hues[j],small?11:13,'left')
     }
   })
   return
 }
 if(mode===3){
   const rows=data.controls.experiment.filter(r=>r.layout==='shuffle')
   const arr=[0,1,5,30,150,300],left=43,right=w-12,y=v=>h-38-(h-86)*v/.7
   text(w/2,15,'Pass 300  ·  12 preparations',white)
   for(const val of [0,1/3,.6]){line(left,y(val),right,y(val),val===1/3?grey:grid,1,[4,3]);text(36,y(val),Math.round(val*100)+'%',grey,11,'right')}
   arr.forEach((v,j)=>{
     const x=left+(j+.5)*(right-left)/6
     for(const [k,key] of ['final','blocked'].entries()){
       const a=avg(rows.filter(r=>+r.gate===v).map(r=>+r[key]))
       const bw=Math.min(21,(right-left)/16)
       c.fillStyle=hues[k];c.fillRect(x+(k-1)*bw+1,y(a),bw-2,y(0)-y(a))
     }
     text(x,h-24,v,grey,11)
   })
   text(w/2,h-8,'Exchange passes',grey,10);text(left,35,'Exchange',mint,11,'left');text(right,35,'Blocked',gold,11,'right')
   return
 }
 if(mode===4){
   const rows=data.controls.merger
   const x=v=>50+(v+.186)/.02*(w-74),y=v=>h-37-(v-.172)/.0022*(h-88)
   text(w/2,13,'March  ·  10 join timings',white)
   for(const v of [.172,.173,.174]){line(50,y(v),w-20,y(v));text(44,y(v),fmt(v,3),grey,11,'right')}
   for(const v of [-.184,-.18,-.176,-.172,-.168])text(x(v),h-23,fmt(v,3),grey,10)
   for(const [k,key] of ['replay','sine_clock_200'].entries()){
     const u=rows.map(r=>+r.delta_L),v=rows.map(r=>+r[key])
     const slope=avg(u.map((a,i)=>(a-avg(u))*(v[i]-avg(v))))/avg(u.map(a=>(a-avg(u))**2))
     curve([Math.min(...u),Math.max(...u)].map(a=>[x(a),y(avg(v)+slope*(a-avg(u)))]),hues[k])
     u.forEach((a,i)=>spot(x(a),y(v[i]),4,hues[k]))
   }
   text(48,34,'Original',mint,11,'left');text(w-20,34,'Matched drive',gold,11,'right')
   text(w/2,h-8,'Incoming ΔL',grey,10);return
 }
 if(mode===5){
   const rows=data.controls.placements
   const left=43,right=w-15,y=v=>h-36-(h-94)*(v-.2)/.6
   text(w/2,14,'Origin accuracy  ·  pass 300',white)
   const keys=['final','blocked','scrambled']
   for(const v of [.2,1/3,.5,.65,.8]){
     line(left,y(v),right,y(v),v===1/3?grey:grid,1,v===1/3?[4,3]:[])
     text(37,y(v),Math.round(v*100)+'%',grey,11,'right')
   }
   for(let j=0;j<12;j++){
     const x=left+(j+.5)*(right-left)/12
     const a=rows.filter(r=>+r.case===j)
     const vals=keys.map(key=>avg(a.map(r=>+r[key])))
     line(x,y(Math.min(...vals)),x,y(Math.max(...vals)),'#4b6178',1.4)
     vals.forEach((v,k)=>spot(x+(k===0?0:k===1?-3:3),y(v),small?3:4,hues[k]))
     text(x,h-22,j+1,grey,10)
   }
   ;['Exchange','Blocked','Scrambled'].forEach((key,k)=>text(w*(1+2*k)/6,35,key,hues[k],11))
   text(w/2,h-8,'Preparation',grey,10);return
 }
 const area=small?w*.91:w*.53,ox=small?w/2:area*.5,oy=h*.49
 const x=frame.x.map(([x,y,z])=>[(x-y)/Math.sqrt(2),(x+y-2*z)/Math.sqrt(6)])
 const scale=Math.min(area*.46,h*.35)/Math.max(...x.flat().map(Math.abs),1e-10)
 for(let j=1;j<=3;j++)spot(ox,oy,Math.min(area*.46,h*.35)*j/3,grid,false)
 text(ox,17,'Occupied sites  ·  [111] view',white,small?11:13)
 // Screen aggregation only. Draw overlapping origins as sectors so drawing order
 // never makes a group appear to occupy a mixed site by itself.
 const marks=[]
 x.forEach(([a,b],k)=>{
   const u=ox+a*scale,v=oy-b*scale
   let m=marks.find(p=>Math.hypot(p.x-u,p.y-v)<6)
   if(!m){m={x:u,y:v,n:0,counts:[0,0,0]};marks.push(m)}
   m.n++;m.x+=(u-m.x)/m.n;m.y+=(v-m.y)/m.n;m.counts[Math.floor(k/40)]++
 })
 for(const m of marks){
   const radius=2+1.85*Math.sqrt(m.n)
   spot(m.x,m.y,radius+1,'#0e1828')
   let angle=-pi/2
   m.counts.forEach((n,k)=>{
     if(!n)return
     const end=angle+tau*n/m.n
     c.beginPath();c.moveTo(m.x,m.y);c.arc(m.x,m.y,radius,angle,end)
     c.fillStyle=hues[k];c.fill();angle=end
   })
 }
 for(let j=0;j<3;j++)text(ox+(j-1)*area*.29,h-13,'Group '+'ABC'[j],hues[j],11)
 if(small)return
 line(area,12,area,h-12)
 const left=area+28,right=w-20
 text((left+right)/2,17,'Resonance by origin',white,13)
 const lo=Math.min(...frame.r),hi=Math.max(...frame.r),X=v=>left+(v-lo)/(hi-lo||1)*(right-left)
 for(let j=0;j<3;j++){
   const y=h*(.23+j*.245)
   line(left,y,right,y);text(left-10,y,'ABC'[j],hues[j])
   const vals=frame.r.slice(j*40,j*40+40)
   vals.forEach((v,k)=>spot(X(v),y+((k*17)%23-11)*h*.0029,2.5,hues[j]+'b0'))
   line(X(avg(vals)),y-h*.057,X(avg(vals)),y+h*.057,white,2)
 }
 text(left,h-17,fmt(lo),grey,11,'left');text(right,h-17,fmt(hi),grey,11,'right')
}
function field(d,data,i,mode){
 const {w,h,text,c,small}=d,n=data.n
 const {fields}=data.frames[i]
 const size=Math.min((w-40)/2,h-66)
 const images=mode===1?[data.first,data.first.map(x=>Math.sign(x))]:fields
 const convert=v=>mode===2?Math.sign(v)*Math.log1p(Math.abs(v)):v
 const max=images.map(f=>Math.max(1e-12,...f.map(v=>Math.abs(convert(v)))))
 for(let j=0;j<2;j++){
    const mid=w*(.26+.48*j),x=mid-size/2,y=(h-size)*.5,bw=size/n
    text(mid,y-17,(mode===1?['First preclip','Input sign']:['Paper RPCO','Signed RPCO'])[j],white,small?11:13)
    images[j].forEach((v,k)=>{
      const s=convert(v)/max[j],m=Math.sqrt(Math.abs(s))
      c.fillStyle=s>=0?'rgb('+[12+83*m,27+206*m,43+165*m]+')':'rgb('+[12+243*m,27+152*m,43+71*m]+')'
      c.fillRect(x+(k%n)*bw,y+Math.floor(k/n)*bw,bw+.3,bw+.3)
    })
    text(mid,y+size+17,'max '+fmt(max[j],3),grey,11)
 }
}
function axis(d,data,i,mode){
 const {w,h,text,c,line,spot,small}=d,p=data.rows[i]
 if(mode===1){
   const names=['full','no_graph','two_thirds','no_kick','no_onsite','isolated','half_turn']
   const labels=['Full model','No graph','Full at ⅔','No kick','No onsite','Graph only','Half-turn']
   const top=36,step=(h-47)/7,left=small?88:135,right=w-(small?62:95)
   text(w/2,15,'Median change  ·  100 updates',white)
   names.forEach((n,j)=>{
     const y=top+(j+.5)*step,v=data.variants[n].one
     text(left-9,y,labels[j],grey,small?11:13,'right')
     line(left,y,right,y,grid,6);line(left,y,left+v*(right-left),y,j===1?gold:mint,7)
     text(right+8,y,fmt(v),white,12,'left')
   })
   return
 }
 const a=data.omega[i],b=data.omega[i+1],cx=w*.25,cy=h/2,R=Math.min(h*.32,w*.179)
 const project=v=>[(v[0]-v[1])/Math.sqrt(2),(v[0]+v[1]-2*v[2])/Math.sqrt(6)]
 const j=mode===2?1:0
 const start=project(a.map(v=>v[j])),end=project(b.map(v=>v[j]))
 const s=R/Math.max(Math.hypot(...start),Math.hypot(...end),1e-12)
 text(cx,17,'Axis (1, 1, 1)',white,small?11:13)
 for(const r of [.5,1])spot(cx,cy,r*R,grid,false)
 for(const flip of [0,1]){
    const angle=pi/6+flip*pi
    const tri=[0,1,2].map(k=>[cx+R*Math.cos(angle+k*tau/3),cy-R*Math.sin(angle+k*tau/3)])
    tri.forEach((pt,k)=>line(...pt,...tri[(k+1)%3],flip?'#785741':'#365e69',1.3))
 }
 for(const [v,col] of [[start,gold],[end,mint]]){
   line(cx,cy,cx+s*v[0],cy-s*v[1],col,2);spot(cx+s*v[0],cy-s*v[1],4,col)
 }
 spot(cx-s*start[0],cy+s*start[1],7,white,false)
 text(cx,h-16,'○  Exact reversal',grey,11)
 const l=w*.54,r=w-23
 text((l+r)/2,17,'Channel shares',white,small?11:13)
 for(let k=0;k<3;k++){
    const y=h*(.22+.25*k)
    text(l,y-14,'ABC'[k],grey,12,'left')
    for(const [index,col,offset] of [[3,gold,0],[6,mint,9]]){
      line(l,y+offset,r,y+offset,grid,6);line(l,y+offset,l+p[index+k]*(r-l),y+offset,col,6)
    }
 }
 text(l,h-16,'Before',gold,11,'left');text(r,h-16,'After',mint,11,'right')
}
function spectrum(d,data,i,mode){
 const {w,h,text,line,small,c}=d,amps=data.spectra[mode],freq=data.bins
 const max=Math.max(...amps),l=24,r=w-24,b=h-36,t=52
 const x=v=>l+(r-l)*v*2
 text(l,15,'Measured FFT',mint,12,'left');text(r,15,'Assigned drive',gold,12,'right')
 for(let j=0;j<=5;j++){line(x(j*.1),t,x(j*.1),b);text(x(j*.1),b+14,fmt(j*.1,1),grey,11)}
 for(const [j,f] of data.assigned.entries()){
   const a=Math.abs(f-Math.round(f))
   line(x(a),t-6,x(a),b,gold,1.2,[5,4])
   text(x(a),t-15,j-Math.floor(data.assigned.length/2),gold,10)
 }
 for(const [k,v] of amps.entries())if(max>1e-14)line(x(freq[k]),b,x(freq[k]),b-(b-t)*Math.sqrt(v/max),mint,Math.max(1,(r-l)/amps.length*.65))
 if(max<=1e-14)text(w/2,h/2,'No varying signal',grey)
 text(w/2,h-6,'Cycles / pass',grey,10)
}
export function diagram(el,view,data,i,mode){
 const d=setup(el)
 if(d.w<10)return
 ;({fingerprint:finger,memory,grid:field,axis,tower:spectrum})[view](d,data,i,mode)
}
