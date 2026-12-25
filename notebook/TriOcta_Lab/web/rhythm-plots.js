import {setup,mint,gold,blue,pink,grey,white,fmt,hues} from './seed-plots.js'
import {mapValue} from './rhythm-math.js'
const pi=Math.PI,tau=2*pi,grid='#2b4159',ink='#0d1725'
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const polar=(x,y,r,t)=>[x+r*Math.cos(t),y-r*Math.sin(t)]
const short=x=>Number(x.toPrecision(3)).toString()
function dial(g,x,y,r,col,ticks=60){
 const {c,line,spot}=g
 const fill=c.createRadialGradient(x,y,0,x,y,r)
 fill.addColorStop(0,'#0b1522');fill.addColorStop(1,col+'16')
 spot(x,y,r,fill)
 for(const f of [.35,.68,1,1.09])spot(x,y,r*f,f===1?col+'75':grid,false)
 for(let i=0;i<ticks;i++){
   const a=tau*i/ticks,major=!(i%(ticks/12))
   line(...polar(x,y,major?r*.89:r*.98,a),...polar(x,y,r*1.04,a),major?col:col+'66',major?1.4:1)
 }
}
function pointer(g,x,y,r,t,col,open=false){
 if(t==null)return
 const {line,spot,c}=g
 const p=polar(x,y,r,t)
 line(x,y,...p,col,open?1.3:2,open?[4,4]:[])
 if(!open){c.shadowBlur=11;c.shadowColor=col}
 spot(...p,open?7:4.5,col,!open)
 c.shadowBlur=0;spot(x,y,3,col)
}
function harmonics(g,d,i,v){
 const {text,curve,spot,c,w,h,small,line}=g
 const r=d.rows[i],prior=d.rows[i-d.lag]
 if(v===2){
   const X=t=>30+(w-60)*t/tau
   for(let j=0;j<2;j++){
     const m=j?6:12,col=j?gold:blue,y=h*(j?.72:.27),a=h*.12
     text(w/2,y-a-17,'cos('+m+'u)  ·  '+(j?'alternating':'constant')+' samples',col,12)
     line(X(0),y,X(tau),y)
     curve(seq(481,k=>[X(tau*k/480),y-a*Math.cos(m*tau*k/480)]),col+'a0')
     for(let k=0;k<12;k++){
       const x=X(k*tau/12),yy=y-a*Math.cos(m*tau*k/12)
       line(x,y,x,yy,col);spot(x,yy,3.6,col)
       if(j)text(x,y+a+17,k,grey,11)
     }
   }
   return
 }
 if(v===1){
   const x=w/2,y=h*.5,R=Math.min(w*.32,h*.34)
   dial(g,x,y,R,mint)
   for(const [j,col] of [mint,gold].entries()){
     const vertices=seq(4,k=>polar(x,y,R*.89,pi/6+j*pi+k*tau/3))
     curve(vertices,col+'aa',1.2);c.fillStyle=col+'0d';c.fill()
     for(const p of vertices)spot(...p,3,col)
   }
   if(prior?.[1]!=null){
     const a=prior[1]
     line(x,y,...polar(x,y,R*1.16,a+pi),gold,2,[5,4])
     spot(...polar(x,y,R*1.16,a+pi),4,gold,false)
     pointer(g,x,y,R,a,white,true)
   }
   pointer(g,x,y,R,r[1],mint)
   text(x,15,'Direction  ·  m = 1',white,13)
   text(x,h-16,r[5]==null?'No pair':'Change  '+fmt(r[5],10),mint,13)
   return
 }
 const y=h*.5,R=Math.min(w*.137,h*.30)
 for(const [j,m] of [3,6,12].entries()){
   const x=w*(2*j+1)/6,col=hues[j],k=6+3*j
   const a=r[1]==null?null:m*r[1],b=prior?.[1]==null?null:m*prior[1]
   dial(g,x,y,R,col,small?24:60)
   const points=m===3?seq(4,k=>polar(x,y,R*.85,k*tau/3)):
     seq(361,k=>polar(x,y,R*(.57+.26*Math.cos(m*tau*k/360)),tau*k/360))
   curve(points,col+'95',1.3);c.fillStyle=col+'14';c.fill()
   if(a!=null&&b!=null)line(...polar(x,y,R,a),...polar(x,y,R,b),col+'99',2.7)
   pointer(g,x,y,R,b,white,true);pointer(g,x,y,R,a,col)
   if(a==null)text(x,y,'—',white,20)
   text(x,y-R*1.12-24,'m = '+m,col,small?13:16)
   text(x,y+R*1.12+23,fmt(r[k+2],small?7:8),white,small?12:15)
   if(!small&&h>2.3*R+118)text(x,y+R*1.12+45,['Triangle','Sixfold','Rosette'][j],grey,12)
 }
}
const left=w=>w<500?41:60
export function pickStart(px,w,d){
 const a=Math.max(-1,Math.min(1,2*(px-left(w))/(w-2*left(w))-1))
 return Math.max(.01,Math.min(100,+Math.exp(d.extent*a).toPrecision(10)))
}
function reciprocal(g,d,i,v){
 const {w,h,c,small,line,text,curve,spot}=g
 const l=left(w),r=w-l,t=45,b=h-46,z=d.extent
 const X=a=>l+(r-l)*(a/z+1)/2,Y=a=>b-(b-t)*(a/z+1)/2
 const rows=d.rows.slice(0,i+1)
 const roots=d.roots.map(([x,,state])=>[Math.log(x),state])
 const col=s=>s==='repelling'?pink:s==='neutral'?gold:white
 if(v===1){
   const y=h*.51
   text(w/2,19,'Position on the positive axis',white,13)
   line(l,y,r,y,grid,2)
   for(const [k,color] of [mint,gold].entries()){
     const a=k?d.rows[0][4]:d.rows[0][3],sy=k?-1:1
     const py=j=>y+sy*(25+(h*.35-25)*j/Math.max(1,i))
     curve(rows.map((row,j)=>[X(row[3+k]),py(j)]),color,2)
     line(X(a),py(0),X(a),y,color,1,[3,3])
     spot(X(a),py(0),5,color,false)
     spot(X(rows[i][k+3]),py(i),4.5,color)
     text(w/2,k?39:h-13,(k?'Partner  ':'Original  ')+fmt(Math.exp(a),4)+' → '+fmt(rows[i][1+k],5),color,12)
   }
   for(const [a,s] of roots){
     const x=X(a)
     line(x,t+11,x,b,col(s)+'70',1,[3,5]);spot(x,y,5,col(s))
     text(x,y-13,short(Math.exp(a)),col(s),11)
   }
   for(let j=0;j<14;j++){
     const a=z*((j+.5)/7-1),x=X(a)
     if(roots.some(([q])=>Math.abs(X(q)-x)<12))continue
     const sign=Math.sign(Math.log(mapValue(Math.exp(a),d.A,d.B))-a)
     curve([[x-3*sign,y-4],[x+2*sign,y],[x-3*sign,y+4]],grey,1.4)
   }
   return
 }
 const n=small?4:6
 for(let j=0;j<=n;j++){
   const a=(2*j/n-1)*z,x=X(a),y=Y(a)
   line(x,t,x,b,grid);line(l,y,r,y,grid)
   text(x,b+15,short(Math.exp(a)),grey,10);text(l-6,y,short(Math.exp(a)),grey,10,'right')
 }
 text(l,20,'f(x)',blue,13,'left');text(r,20,small?'x₀  /  1/x₀':'Original        Partner',grey,12,'right')
 if(!small){spot(r-174,20,4,mint);spot(r-62,20,4,gold)}
 line(l,b,r,t,grey,1.1,[5,5])
 curve(seq(501,k=>{const a=(k/250-1)*z;return [X(a),Y(Math.log(mapValue(Math.exp(a),d.A,d.B)))]}),blue,2)
 for(const [a,s] of roots){
   spot(X(a),Y(a),6,col(s),false)
   if(a===0||Math.abs(X(a)-X(0))>60)text(X(a),Y(a)+(a>0?17:-16),short(Math.exp(a)),col(s),11)
 }
 for(const [k,color] of [mint,gold].entries()){
   const p=rows.map(row=>row[3+k])
   const pts=[[X(p[0]),b]]
   for(let j=1;j<p.length;j++)pts.push([X(p[j-1]),Y(p[j])],[X(p[j]),Y(p[j])])
   curve(pts,color,1.9)
   spot(X(p[0]),b,4.5,color,false);spot(...pts.at(-1),4,color)
 }
 text(w/2,h-10,'x   ·   logarithmic scale',grey,11)
}
function dwell(g,d,r){
 const {c,w,h,line,spot,curve,text,small}=g
 const x=w*.285,y=h*.5,R=Math.min(w*.202,h*.35)
 const a=r[1]*2
 dial(g,x,y,R,blue)
 const radius=u=>R*(.54+.33*d.eta*Math.cos(6*u+12*d.phi))
 const P=u=>polar(x,y,radius(u),u)
 const petals=seq(481,k=>P(k*tau/480))
 curve(petals,mint,1.7);c.fillStyle=mint+'22';c.fill()
 for(let k=0;k<12;k++){
   const u=k*tau/12
   line(x,y,...polar(x,y,R*.88,u),blue+'55',1,[3,4])
 }
 c.beginPath();c.arc(x,y,R*1.09,0,-a%tau,true)
 c.strokeStyle=gold;c.lineWidth=3;c.stroke()
 pointer(g,x,y,R,a,gold);spot(...P(a),3.8,mint)
 text(x,18,'1 turn = π',blue,12)
 text(x,h-18,fmt(r[3],4)+' turns',white,small?11:13)
 const l=w*.57,right=w-(small?43:66),top=40,dy=(h-67)/12
 const scale=r[2]?Math.max(1/6,Math.max(...r.slice(11))/r[2]):1/6
 text((l+w)*.5-12,18,'Dwell time · %',white,12)
 for(let j=0;j<12;j++){
   const t=top+dy*(j+.5),ratio=r[2]?r[j+11]/r[2]:0,active=j===Math.floor((r[3]%1)*12)
   const color=active?gold:blue
   text(l-7,t,j*15+'°',active?gold:grey,small?9:11,'right')
   c.fillStyle=grid;c.fillRect(l,t-dy*.22,right-l,dy*.44)
   c.fillStyle=color;c.fillRect(l,t-dy*.22,(right-l)*ratio/scale,dy*.44)
   text(right+6,t,r[2]?(ratio*100).toFixed(small?1:2):'—',color,small?9:11,'left')
 }
 const uniform=l+(right-l)/(12*scale)
 line(uniform,top,uniform,h-26,white,1,[3,3]);text(uniform,h-12,'8⅓%',grey,10)
}
function phase(g,d,i,v){
 const {w,h,line,text,spot,curve,c,small}=g,r=d.rows[i]
 if(v===0)return dwell(g,d,r)
 const l=small?53:75,b=h-45,t=44,right=w-26
 function frame(lo,hi){
   const y=a=>b-(a-lo)*(b-t)/(hi-lo)
   for(let k=0;k<=4;k++){
     const a=lo+k*(hi-lo)/4
     line(l,y(a),right,y(a));text(l-6,y(a),short(a),grey,10,'right')
   }
   line(l,y(0),right,y(0),'#6e8298')
   return y
 }
 if(v===1||v===3){
   const cycles=v===3?d.full:d.cycles
   if(!cycles.length)return text(w/2,h/2,'Divergence before the first full circuit',gold,12)
   const max=small?10:30,at=d.cycles.findIndex(q=>q[3]>=i)
   const from=Math.max(0,Math.min(at-Math.floor(max/2),cycles.length-max))
   const a=cycles.slice(from,from+max)
   const height=Math.max(1e-12,...a.flatMap(q=>[Math.abs(q[8]),Math.abs(q[9])]))*1.11
   const Y=frame(-height,height),dx=(right-l)/a.length
   text(w*.33,18,'Angle mean',mint,12);text(w*.7,18,'Time mean',gold,12)
   for(const [j,q] of a.entries()){
     const x=l+dx*(j+.5)
     if(!q[1]){c.fillStyle=pink+'16';c.fillRect(x-dx/2,t,dx,b-t)}
     if(j+from===at)line(x,t,x,b,white,1,[4,4])
     for(const k of [0,1]){
       const xx=x+(2*k-1)*Math.min(dx*.16,6)
       line(xx,Y(0),xx,Y(q[8+k]),hues[k],Math.min(dx*.22,5))
       spot(xx,Y(q[8+k]),2.8,hues[k])
     }
     if(j%Math.ceil(35/dx)===0)text(x,b+15,q[0],q[1]?grey:pink,10)
   }
   text(w/2,h-10,at>=cycles.length?'Cursor in partial circuit':a.at(-1)[1]?'Circuit number':'Circuit number  ·  pink = partial',grey,11)
 }else{
   const y0=d.rows[0][5],Y=frame(Math.min(0,y0-d.rate*pi*d.turns),y0)
   const X=a=>l+(right-l)*a/d.turns
   text(w*.3,18,'Y = κ^(2−p)',mint,12);text(w*.7,18,'Unmodulated',gold,12)
   for(let k=0;k<=5;k++){
     const v=k*d.turns/5
     text(X(v),b+16,short(v),grey,10)
   }
   curve(d.rows.map(q=>[X(q[3]),Y(q[5])]),mint,2.2)
   line(l,Y(y0),right,Y(y0-d.rate*pi*d.turns),gold,1.6,[6,4])
   if(d.full.length<45)for(const q of d.full)spot(X(q[0]),Y(d.rows[q[3]][5]),2.5,white)
   line(X(r[3]),t,X(r[3]),b,white,1,[3,4])
   spot(X(r[3]),Y(r[5]),4,mint);spot(right,Y(0),6,pink,false)
   text(w/2,h-10,'Unwrapped travel  ·  turns',grey,11)
 }
}
export function rhythmPlot(el,view,data,i,mode){
 const g=setup(el)
 if(!g.w||!g.h)return
 const bg=g.c.createRadialGradient(g.w/2,g.h/2,0,g.w/2,g.h/2,g.w*.54)
 bg.addColorStop(0,'#102337');bg.addColorStop(1,'#0c1522')
 g.c.fillStyle=bg;g.c.fillRect(0,0,g.w,g.h)
 const draw={harmonics,attractors:reciprocal,averaging:phase}[view]
 draw(g,data,i,mode)
}
