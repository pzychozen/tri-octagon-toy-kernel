import {setup,mint,blue,gold,pink,white,grey,fmt} from './seed-plots.js'
import {angles,couplings,fields,projection} from './planar-math.js'
const colors=[gold,blue,mint],regimes=[mint,gold,pink],grid='#294058',ink='#0a1420'
const seq=(n,fn)=>Array.from({length:n},(_,k)=>fn(k))
const scale=(a,b,l,r)=>v=>l+(r-l)*(v-a)/(b-a||1)
const clean=x=>Number(x.toPrecision(3)).toString()
const indexOfX=(x,l,r,n)=>Math.max(0,Math.min(n-1,Math.round((x-l)/(r-l)*(n-1))))
function chart(g,l,r,t,b,lo,hi,n=4){
 const {line,text}=g
 const Y=scale(lo,hi,b,t)
 for(let j=0;j<=n;j++){
   const y=b+(t-b)*j/n
   line(l,y,r,y,grid)
   text(l-7,y,clean(lo+(hi-lo)*j/n),grey,10,'right')
 }
 return Y
}
function ring(g,x,y){
 if(!Number.isFinite(y))return
 g.spot(x,y,7,white,false);g.spot(x,y,4,white);g.spot(x,y,2,ink)
}
function nearest(hits,x,y){
 let best=Infinity,result
 for(const [u,v,value] of hits){
   const dist=(u-x)**2+(v-y)**2
   if(dist<best){best=dist;result=value}
 }
 return best<900?result:null
}
function badge(g,x,y,col,label){
 g.spot(x-10,y,3.6,col)
 g.text(x,y,label,white,g.small?10:12,'left')
}
function matching(g,d,i,v,p){
 const {w,h,small,text,spot,line,c}=g
 const a=d.pair,names=[fields[p.signal],p.signal==='E_tr'?'Spectral peak':'Energy']
 const hits=[]
 if(v===0){
   for(const [k,pair] of [a,d.companion].entries()){
     const l=w*k/2+(small?27:45),r=w*(k+1)/2-(small?12:24),t=56,b=h-45
     const X=scale(1,pair.ids.length,l,r),Y=scale(1,pair.ids.length,b,t)
     const col=k?gold:mint
     text((l+r)/2,15,names[k],col,small?12:14)
     text((l+r)/2,33,pair.same==null?'Flat reading':pair.same+' / '+pair.ids.length+' unchanged',grey,small?10:12)
     for(const tick of [1,25,50,75,pair.ids.length]){
       line(l,Y(tick),r,Y(tick));line(X(tick),t,X(tick),b)
       if(!small||tick===1||tick===50||tick>95){
         text(X(tick),b+13,tick,grey,10);text(l-5,Y(tick),tick,grey,10,'right')
       }
     }
     line(l,b,r,t,'#b6c4d9',1,[4,4])
     for(const j of pair.ordered){
       const x=X(pair.rx[j]),y=Y(pair.ry[j])
       spot(x,y,small?2.2:3.5,col+'bc')
       hits.push([x,y,{index:j}])
     }
     if(pair.ordered.includes(i)){
       const x=X(pair.rx[i]),y=Y(pair.ry[i])
       line(l,y,x,y,white,1,[3,4]);line(x,y,x,b,white,1,[3,4])
       ring(g,x,y)
       const left=x>(l+r)/2,offset=left?12:-12
       text(x+(left?-11:11),Math.max(t,Math.min(b,y+offset)),'#'+(i+1),white,11,left?'right':'left')
     }else text((l+r)/2,h*.51,pair.ordered.length?'Invalid pair':'No distinct ranks',grey,11)
   }
   text(w/2,h-10,'Earlier rank →    ·    Later rank ↑',grey,11)
 }else if(v===1){
   const l=small?41:62,r=w-23,t=40,b=h-40
   const top=Math.max(0,...a.error.filter(v=>v!=null&&v!==0).map(x=>Math.ceil(Math.log10(Math.abs(x)))))
   const X=scale(0,99,l,r),Y=chart(g,l,r,t,b,-16,top)
   text(w/2,16,'log₁₀ |relative residual|   ·   '+a.common+' within tolerance',white,small?10:13)
   line(l,Y(-12),r,Y(-12),gold,1.3,[5,4])
   text(r,Y(-12)-12,'10⁻¹²',gold,11,'right')
   for(const j of a.ids){
     const delta=Math.abs(a.error[j]),x=X(j),y=Y(Math.max(-16,Math.log10(delta)))
     const color=delta>1e-12?pink:mint
     line(x,b,x,y,color+'60',1.3)
     spot(x,y,small?2:3,color)
     if(j===i)ring(g,x,y)
     if(delta>1e-12&&a.ids.length-a.common<=6)text(x,y-11,'#'+(j+1),pink,11)
     hits.push([x,y,{index:j}])
   }
   for(const j of [0,19,39,59,79,99])text(X(j),b+14,j+1,grey,10)
   text(w/2,h-9,'Seed ID',grey,11)
   return x=>({index:indexOfX(x,l,r,100)})
 }else if(v===2){
   if(!a.ordered.includes(i))return text(w/2,h/2,'No valid rank pair for this seed',grey,12)
   const l=w*.27,r=w*.73,t=46,b=h-28,n=a.ids.length
   const y=scale(1,n,t,b)
   text(l,16,'Earlier',grey,12);text(r,16,'Later',grey,12)
   for(const j of a.ordered)line(l,y(a.rx[j]),r,y(a.ry[j]),blue+'42')
   const order=a.ordered.slice().sort((u,v)=>Math.abs(a.rx[u]-a.rx[i])-Math.abs(a.rx[v]-a.rx[i])).slice(0,Math.min(9,Math.floor((b-t)/21)))
   const left=order.slice().sort((u,v)=>a.rx[u]-a.rx[v]),right=order.slice().sort((u,v)=>a.ry[u]-a.ry[v])
   c.fillStyle='#0f1e30';c.fillRect(l-5,t-10,r-l+10,b-t+20)
   const Y=scale(0,order.length-1,t,b)
   for(const j of order){
     const s=Y(left.indexOf(j)),e=Y(right.indexOf(j)),col=j===i?mint:a.rx[j]!==a.ry[j]?gold:blue
     line(l,s,r,e,col,j===i?3:1.3);spot(l,s,4,col);spot(r,e,4,col)
     text(l-11,s,'#'+(j+1)+' · '+a.rx[j],col,small?10:13,'right')
     text(r+11,e,a.ry[j]+' · #'+(j+1),col,small?10:13,'left')
     hits.push([l,s,{index:j}],[r,e,{index:j}])
   }
   text(w/2,h-9,'Nearest earlier ranks · labels show global ranks',grey,small?10:11)
 }else{
   const q=d.cal,l=small?19:43,r=w-l
   if(q.flat)return text(w/2,h/2,'Flat measurement · no matching',grey,12)
   text(w/2,19,'Known pairs  '+q.train.length+'    ·    Candidates  '+q.n,white,small?11:13)
   for(const [j,[s,val,col]] of [['Fixed split',q.hits,blue],['Mean of '+p.splits,q.mean,mint],['Shuffled',q.shuffled,gold]].entries()){
     const y=46+j*(h-100)/3
     text(l,y,s,col,12,'left');text(r,y,fmt(val,2)+' / '+q.n,white,12,'right')
     c.fillStyle=grid;c.fillRect(l,y+12,r-l,10);c.fillStyle=col;c.fillRect(l,y+12,(r-l)*val/q.n,10)
   }
   const dx=(r-l)/100
   for(const [j,row] of d.rows.entries()){
     c.fillStyle=row[13]==='calibration'?blue:row[13]==='invalid'?grey:row[15]===1?mint:row[15]>0?gold:pink
     c.fillRect(l+j*dx,h-49,Math.max(1,dx-1),16)
   }
   spot(l+(i+.5)*dx,h-55,3.5,white)
   text(w/2,h-15,'Fixed split · blue trained, mint correct, pink missed',grey,small?10:11)
   return (x,y)=>y>h-65?{index:indexOfX(x,l+dx/2,r-dx/2,100)}:null
 }
 return (x,y)=>nearest(hits,x,y)
}
function scan(g,d,i,v,p){
 const {w,h,c,text,line,spot,small}=g
 const hits=[],l=small?41:64,r=w-20
 if(v===1){
   const t=51,b=h-45,X=scale(0,.23,l,r),Y=chart(g,l,r,t,b,0,100)
   line(l,Y(50),r,Y(50),white,1,[4,4])
   for(const [j,q] of d.curves.entries()){
     const color=colors[j],coords=[]
     badge(g,w*(j+.7)/3,17,color,q.deg+'°')
     for(const cell of q.points){
       const x=X(d.projected?projection(cell.a,q.deg):cell.a)
       const y=Y(p.event==='runaway'?cell.counts[2]:100-cell.counts[0])
       coords.push([x,y]);hits.push([x,y,{cell}])
     }
     g.curve(coords,color,2)
     for(const pt of coords)spot(...pt,3.5,color)
     if(q.mid!=null)spot(X(d.projected?projection(q.mid,q.deg):q.mid),Y(50),7,color,false)
     if(q.deg===p.deg)ring(g,...coords[couplings.indexOf(p.alpha)])
   }
   for(const a of [0,.05,.1,.15,.2,.23])text(X(a),b+14,a,grey,10)
   text(w/2,h-9,(d.projected?'α cos θ':'Coupling α')+'  ·  fraction in %',grey,11)
   return (x,y)=>nearest(hits,x,y)
 }
 const start=small?38:54,dx=(r-start)/8,dy=(h-135)/3
 if(v===0){
   text(w/2,17,(p.event==='runaway'?'Runaway':'Amplified or runaway')+'   ·   count per 100',white,small?11:13)
   for(const [j,deg] of angles.entries()){
     const y=39+j*dy
     text(start-9,y+dy/2,deg+'°',colors[j],small?10:13,'right')
     for(let k=0;k<8;k++){
       const cell=d.cells[8*j+k],x=start+k*dx
       const count=p.event==='runaway'?cell.counts[2]:100-cell.counts[0]
       c.beginPath();c.roundRect(x+2,y+2,dx-4,dy-4,5)
       c.fillStyle='rgb('+[27+194*count/100,48+51*count/100,70+61*count/100].join(',')+')';c.fill()
       if(cell===d.current){c.lineWidth=2;c.strokeStyle=mint;c.stroke()}
       text(x+dx/2,y+dy/2,count,count>=65?ink:white,small?12:16)
       if(!j)text(x+dx/2,39+dy*3+12,cell.a.toFixed(2),grey,small?10:12)
     }
   }
 }
 const n=v===0?100:10,top=v===0?h-58:41,sx=(r-start)/n,sy=v===0?18:(h-84)/10
 for(const [j,label] of ['Stable','Amplified','Runaway'].entries())badge(g,(j+.55)*w/3,v===0?h-15:18,regimes[j],label)
 for(const [k,run] of d.current.runs.entries()){
   const x=start+(k%n)*sx,y=top+Math.floor(k/n)*sy
   c.fillStyle=regimes[run.score]+(v===0?'cf':'44')
   c.fillRect(x+1,y+1,Math.max(.8,sx-2),sy-2)
   if(v!==0)text(x+sx/2,y+sy/2,k+1,regimes[run.score],small?10:12)
   if(k===i||!run.valid){c.strokeStyle=run.valid?white:pink;c.lineWidth=2;c.strokeRect(x+1,y+1,sx-2,sy-2)}
 }
 if(v!==0)text(w/2,h-16,'Selected seed  '+(i+1)+'  ·  '+d.current.runs[i].regime,white,12)
 else spot(start+sx*(i+.5),top-6,3,white)
 return (x,y)=>{
   if(x<start||x>=r)return
   if(y>=top&&y<top+sy*(100/n))return {index:Math.floor((x-start)/sx)+n*Math.floor((y-top)/sy)}
   if(v===0&&y>=39&&y<39+dy*3)return {cell:d.cells[8*Math.floor((y-39)/dy)+Math.floor((x-start)/dx)]}
 }
}

function growth(g,d,i,v,p){
 const {w,h,small,text,line,spot,curve,c}=g
 const t=46,b=h-44,l=small?53:75,r=w-27
 if(v<2){
   const key=v?'K':'late'
   const points=d.cells.map(h=>h[key].map(Math.log10))
   const X=scale(.02,.23,l,r),val=d.current.runs[i][key],mark=val?Math.log10(val):null
   const lo=Math.floor(Math.min(...points.flat(),mark??100)),hi=Math.ceil(Math.max(...points.flat(),mark??-100))
   const Y=chart(g,l,r,t,b,lo,hi)
   for(const [j,deg] of angles.entries()){
     const col=colors[j],arr=points.slice(j*8,j*8+8)
     badge(g,w*(j+.7)/3,18,col,deg+'°')
     const coords=k=>arr.map((a,index)=>[X(couplings[index]),Y(a[k])])
     curve([...coords(0),...coords(2).reverse()],col+'35',.6);c.fillStyle=col+'22';c.fill()
     curve(coords(1),col,deg===p.deg?2.7:1.4)
     for(const pt of coords(1))spot(...pt,deg===p.deg?4:2.5,col)
   }
   line(X(p.alpha),t,X(p.alpha),b,white,1,[3,5])
   if(mark!=null)ring(g,X(p.alpha),Y(mark))
   for(const a of couplings)text(X(a),b+15,a.toFixed(2),grey,10)
   text(w/2,h-9,'Coupling α   ·   '+(v?'log₁₀ K':'log₁₀ late gain'),grey,11)
   return x=>({cell:d.cells[angles.indexOf(p.deg)*8+indexOfX(x,l,r,8)]})
 }
 const X=scale(0,99,l,r),keys=v===2?[2,3]:[5,6]
 const values=d.rows.flatMap(row=>keys.map(k=>row[k])).filter(Number.isFinite)
 const low=Math.min(...values),high=Math.max(...values),pad=Math.max(1e-4,(high-low)*.12)
 const Y=chart(g,l,r,t,b,low-pad,high+pad)
 if(v===2&&low-pad<=0&&high+pad>=0)line(l,Y(0),r,Y(0),grey,1,[4,4])
 for(const [j,k] of keys.entries()){
   const col=j?mint:gold
   badge(g,w*(.24+.35*j),17,col,(v===2?['log Q₅₀','log Q₁₀₀']:['Stored log','Valid log'])[j])
   d.rows.forEach((row,n)=>{if(row[k]!=null)spot(X(n),Y(row[k]),j?2.4:3.4,row[7]&&v===3?pink:col)})
 }
 line(X(i),t,X(i),b,white,1,[3,3])
 for(const k of keys)if(d.rows[i][k]!=null)ring(g,X(i),Y(d.rows[i][k]))
 for(const j of [0,19,39,59,79,99])text(X(j),b+14,j+1,grey,11)
 text(w/2,h-9,'Seed ID',grey,11)
 return x=>({index:indexOfX(x,l,r,100)})
}
function saturation(g,d,i,v,p){
 const {w,h,small,curve,text,spot,line}=g
 const t=45,b=h-44,l=small?56:75,r=w-25
 if(v===1){
   const max=Math.max(.15,d.limit,p.initial)*1.24
   const X=scale(0,max,l,r),a=seq(301,j=>j*max/300),f=x=>x*(d.lambda-p.gamma*x*x)
   const ys=a.map(f),Y=chart(g,l,r,t,b,Math.min(...ys),Math.max(...ys)+Math.max(...ys.map(Math.abs))*.12)
   text(w/2,15,'dA/dt  =  λA − γA³',white,13)
   line(l,Y(0),r,Y(0),grey);curve(a.map(z=>[X(z),Y(f(z))]),blue,2)
   for(let k=1;k<14;k++){
     const x=X(max*k/14),y=Y(0),s=Math.sign(f(max*k/14))
     curve([[x-3*s,y-3],[x+2*s,y],[x-3*s,y+3]],s>0?mint:gold)
   }
   for(let k=0;k<6;k++)text(X(k*max/5),b+14,clean(k*max/5),grey,10)
   spot(X(d.limit),Y(0),6,mint,false);ring(g,X(d.rows[i][2]),Y(d.rows[i][6]))
   text(w/2,h-10,'Amplitude A',grey,11)
   return x=>({index:d.rows.reduce((j,row,k)=>Math.abs(X(row[2])-x)<Math.abs(X(d.rows[j][2])-x)?k:j,0)})
 }
 const X=scale(0,p.horizon,l,r),log=v===2
 if(log&&!p.initial)return text(w/2,h/2,'Zero start · log amplitude undefined',grey,12)
 const F=log?Math.log10:x=>x
 const keys=log?[5,2]:[3,4,2],values=d.rows.flatMap(row=>keys.map(k=>F(row[k])))
 const hi=Math.max(...values),lo=Math.min(...values),pad=(hi-lo||1)*.1
 const Y=chart(g,l,r,t,b,log?lo-pad:0,hi+pad)
 const cols={2:mint,3:gold,4:blue,5:pink},labs={2:'Amplitude',3:'Limit',4:'Threshold',5:'Linear'}
 for(const [j,k] of keys.entries()){
   badge(g,(j+.30)*w/keys.length,16,cols[k],labs[k])
   curve(d.rows.map(row=>[X(row[1]),Y(F(row[k]))]),cols[k],k===2?2.6:1.3)
 }
 if(!log&&d.crossing!=null)spot(X(d.crossing),Y(d.hit===0?p.initial:p.bound),6,blue,false)
 const row=d.rows[i]
 line(X(row[1]),t,X(row[1]),b,grey,1,[4,4]);ring(g,X(row[1]),Y(F(row[2])))
 for(let j=0;j<=5;j++)text(X(j*p.horizon/5),b+14,clean(j*p.horizon/5),grey,11)
 text(w/2,h-10,log?'Time  ·  log₁₀ amplitude':'Time',grey,11)
 return x=>({index:indexOfX(x,l,r,401)})
}
export function planarPlot(el,view,d,i,v,p){
 const g=setup(el)
 if(g.w<10||g.h<10)return
 const bg=g.c.createLinearGradient(0,0,0,g.h)
 bg.addColorStop(0,'#0d1725');bg.addColorStop(1,'#102134')
 g.c.fillStyle=bg;g.c.fillRect(0,0,g.w,g.h)
 return {planes:scan,growth,matching,saturation}[view](g,d,i,v,p)
}
