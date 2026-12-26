const $=id=>document.getElementById(id),F=M.frame(mesh),{add,mul,dot,sub,unit,cross,rad}=M
const {cos,sin,PI,sqrt,abs,min,max,hypot}=Math,τ=PI*2,deg=x=>x*rad,clip=(x,a,b)=>max(a,min(b,x)),round=(x,n=3)=>Math.abs(x)<.5*10**-n?(0).toFixed(n):x.toFixed(n)
const green='#65e7cd',blue='#83b2fa',amber='#ffc381',white='#e9f2ff',pink='#ff86ab',muted='#a4bdcf'
let angle=30,view='orbit',az=134,el=20,zoom=1,running=false,tab=0,last=0,drag=null,schedule
const sign=(v,i)=>v&(1<<i)?-1:1
const faces=M.wires.map(([a,b],idx)=>{
  const fixed=M.I.filter(i=>!((a^b)&1<<i)),flags=M.flags.filter(f=>(f.v===a&&f.end===b)||(f.v===b&&f.end===a))
  return {idx,a,b,fixed,flags}
})
const width=()=>clip(+$('width').value||100,.001,100000),scale=()=>+$('scale').value
function ctx(id){
 const c=$(id),w=c.clientWidth,h=c.clientHeight,p=min(2,devicePixelRatio||1)
 if(c.width!==Math.round(w*p)||c.height!==Math.round(h*p)){c.width=Math.round(w*p);c.height=Math.round(h*p)}
 const b=c.getContext('2d');b.setTransform(p,0,0,p,0,0);b.clearRect(0,0,w,h)
 return {b,w,h}
}
function path(b,pts,color,lw=1,fill=null,dash=[]){
 if(!pts.length)return
 b.beginPath();pts.forEach(([x,y],j)=>j?b.lineTo(x,y):b.moveTo(x,y))
 if(fill){b.fillStyle=fill;b.fill()}
 if(color){b.strokeStyle=color;b.lineWidth=lw;b.setLineDash(dash);b.stroke();b.setLineDash([])}
}
function ring(b,[x,y],r,c,fill,lw=1){b.beginPath();b.arc(x,y,r,0,τ);if(fill){b.fillStyle=fill;b.fill()}if(c){b.strokeStyle=c;b.lineWidth=lw;b.stroke()}}
function text(b,x,y,s,col=muted,size=12,align='left'){
 b.fillStyle=col;b.textAlign=align;b.font='500 '+size+'px "Segoe UI",sans-serif';b.fillText(s,x,y)
}
const run=(n,fn)=>Array.from({length:n+1},(_,k)=>fn(k/n))
const tip=(L,a,j)=>mul(L.axes[j],sign(a,j)*L.r*2/sqrt(3))
function poly(L,f){return [L.points[f.a],tip(L,f.a,f.fixed[0]),L.points[f.b],tip(L,f.a,f.fixed[1])]}
const middle=pts=>mul(pts.reduce(add),1/pts.length)
function at(t){
 const s=scale(),mode=$('fit').value,fit=sqrt(6)/8*M.ratio(t)
 const R=mode==='nested'?s*F.d:mode==='fixed'?sqrt(6)/8:fit
 const ratio=R/fit
 return {s,R,ratio,effective:s*ratio}
}
function detect(t){
 const p=at(t),a=Math.abs(G.mod(t+30,60)-30),h=G.supports(p.effective,t),rim=max(...h)
 const patch=a>=15?p.s*p.R-F.d:rim
 return {...p,rim,patch,count:h.filter(x=>x>1e-12).length}
}
function reading(t){
 const D=detect(t),id=+$('panel').value,p=F.panels[id],g=G.gate(F,D.effective,t),q=g.panels[id]
 const L={...g.inner,r:D.R}
 L.points=M.V.map(v=>mul(L.axes.map((e,i)=>mul(e,sign(v,i))).reduce(add),L.r/sqrt(3)))
 const leading=faces.map(f=>({f,value:dot(middle(poly(L,f)),p.n)})).sort((a,b)=>b.value-a.value)[0].f
 const h=[-p.n[1],p.n[0],0],plane=mul(p.n,p.dist),rc=sqrt(max(0,g.inner.r**2-F.d**2))
 const cuts=q.arcs.flatMap(a=>a.cuts.map(c=>c.point))
 const get=a=>add(plane,add(mul(h,rc*cos(a)),[0,0,rc*sin(a)]))
 const angles=[0,...cuts.map(v=>G.mod(Math.atan2(v[2],dot(v,h)),τ)),τ].sort((a,b)=>a-b)
 const pieces=[]
 if(D.patch>1e-12)for(let i=1;i<angles.length;i++){
    const lo=angles[i-1],hi=angles[i],mid=get((lo+hi)/2)
    if(hi-lo<1e-10)continue
    if(L.axes.filter(e=>abs(dot(mid,e))>=g.inner.r/sqrt(3)-1e-11).length>=2)pieces.push(run(64,x=>get(lo+(hi-lo)*x)))
 }
 return {...D,p,q,id,L,g,leading,h,cuts,pieces,plane,rc}
}
function project(w,h,look,raise,factor,center=[0,0,0]){
 const a=deg(look),e=deg(raise),right=[-sin(a),cos(a),0],toward=[cos(e)*cos(a),cos(e)*sin(a),sin(e)],up=cross(toward,right)
 return v=>{const d=sub(v,center);return [w/2+factor*dot(d,right),h/2-factor*dot(d,up),dot(d,toward)]}
}
function draw(D){
 const {b,w,h}=ctx('space'),one=view==='face',top=view==='top',L=D.L,fid=D.leading.idx
 const to=project(w,h,top?90:one?150+D.id*120:az,top?90:one?0:el,min(w/(one?1.18:1.48),h/(one?1.16:1.52))*zoom,one?D.plane:[0,0,0])
 b.lineCap='round';b.lineJoin='round'
 const line=(pts,...a)=>path(b,pts.map(to),...a)
 const shown=faces.filter(f=>!one||f.idx===fid)
 const active=abs(D.ratio-1)<1e-10
 if($('shell').checked){
    for(const [j,p] of F.panels.entries()){
       if(one&&j!==D.id)continue
       line([...p.pts,p.pts[0]],j===D.id?'#83b2facf':'#6998cf87',1.4,j===D.id?'#558fc810':'#497da00a')
       for(const v of p.pts)ring(b,to(v),2.1,null,'#9fcaff')
       if(one)line([p.pts[0],p.pts[4]],'#6580a345',1,null,[3,5])
    }
 }
 const aligned=f=>active&&F.panels.some(p=>poly(L,f).every(v=>abs(dot(v,p.n)-p.dist)<1e-9))
 const rhombs=shown.map(f=>({f,pts:poly(L,f),front:to(middle(poly(L,f)))[2]})).sort((a,b)=>a.front-b.front)
 if($('rhomb').checked)for(const {f,pts,front} of rhombs){
    const focus=aligned(f),color=focus?amber:front<0&&!one?'#5acfbb65':green
    line([...pts,pts[0]],color,focus?2.3:1.35,focus?'#ffc38118':'#58ceb909')
    for(const v of [pts[1],pts[3]])ring(b,to(v),2.9,'#0b182a',color)
 }
 if($('cube').checked)for(const f of shown)line([L.points[f.a],L.points[f.b]],'#e2eaffbf',1.25,null,[5,5])
 if($('tetra').checked&&!one)for(const [a,c] of M.tetra)line([L.points[a],L.points[c]],(a===0||[3,5,6].includes(a))?'#c0a3ffc9':'#8794efbe',1.15)
 if($('lens').checked)for(const {f,front} of rhombs){
    const pts=f.flags.flatMap(a=>run(36,u=>M.arc(L,a,u)))
    line(pts,front<0&&!one?'#ecad6563':'#ffc581d9',1.2,front<0&&!one?'#ffbf760a':'#ffbb6621')
 }
 if($('inside').checked){
    for(const f of shown)for(const a of f.flags){
       const hot=D.q.arcs[a.id].active
       line(run(36,u=>M.arc(D.g.inner,a,u)),hot?pink:one?'#ffa7c7c2':'#f1a1b658',hot?2:1.1)
    }
    if(!one&&$('rhomb').checked)for(const v of poly(L,D.leading).map(x=>mul(x,D.s)))ring(b,to(v),2,null,'#e3a4ba')
    for(const piece of D.pieces)line(piece,'#fff3ad',2.5)
    for(const v of D.cuts)ring(b,to(v),4,'#162633',pink)
 }
 if($('cube').checked||$('rhomb').checked)for(const j of (one?[D.leading.a,D.leading.b]:M.V)){
    const pt=to(L.points[j]);ring(b,pt,3.1,'#0c1a27',white)
    if(one)text(b,pt[0]+8,pt[1]-8,j,white,14)
 }
 if(!one&&$('rhomb').checked&&active){
    for(const p of F.panels){
       const hits=[...L.points,...M.I.flatMap(j=>[tip(L,0,j),tip(L,7,j)])].filter(x=>abs(dot(x,p.n)-p.dist)<1e-9)
       if(hits.length===2)line(hits,amber,2.7)
    }
 }
 text(b,16,h-16,top?'0–7 axis':one?'Panel '+'ABC'[D.id]+'  /  Edge '+D.leading.a+'–'+D.leading.b:'Drag to orbit   ·   Scroll to zoom')
 text(b,w-16,h-16,(100*zoom).toFixed(0)+'%',muted,12,'right')
}
function cut(D){
 const {w,h,b}=ctx('section'),base=[w/2,h/2],z=min(w,h)*.43/max(D.rc,.095)
 const proj=v=>[w/2+dot(v,D.h)*z,h/2-v[2]*z]

 path(b,[[0,h/2],[w,h/2]],'#223b51');path(b,[[w/2,0],[w/2,h]],'#223b51')
 if(D.rc>0){
   b.setLineDash([3,4]);ring(b,base,z*D.rc,'#50697e',null);b.setLineDash([])
   for(const a of D.pieces)path(b,a.map(proj),amber,3)
   for(const c of D.cuts)ring(b,proj(c),4.5,'#152536',pink)
 }else if(abs(D.patch)<1e-10)ring(b,base,4,null,amber)
 if(D.patch< -1e-10)text(b,w/2,h/2-7,'No intersection',muted,13,'center')
 text(b,0,14,'Panel slice',muted,12)
 const length=10**Math.floor(Math.log10(56*width()/z)),px=z*length/width()
 path(b,[[w-px-4,h-13],[w-4,h-13]],'#b4c9dc',2)
 text(b,w-4,h-20,String(Number(length.toPrecision(1)))+' mm',muted,11,'right')
}
function measure(D){
 const W=width(),mm=x=>round(x*W,W<10?6:3)+' mm',a=D.R/sqrt(3)
 const flush=abs(D.ratio-1)<1e-9,flat=abs(G.mod(angle,60)-30)<1e-8
 $('contact').textContent=flush?flat?'3 faces flush':'3 edges touching':'Clear'
 $('theta').textContent=round(angle,2)+'°';$('dial').value=angle
 $('scaleText').textContent=round(D.s,4);$('panelTitle').textContent='Panel '+'ABC'[D.id]+' · '+D.leading.a+'–'+D.leading.b
 $('readout').textContent=D.q.count+(D.q.count===1?' rim · ':' rims · ')+D.q.roots+' hits'
 $('summary').textContent=D.q.count?'Open · '+D.q.active.map(i=>'flag '+i).join(' + '):D.q.tangent.length?'Rim tangency · no positive opening':D.patch>1e-12?'Rim closed · filled lens intersects':abs(D.patch)<1e-10?'Filled lens just touches':'Both measurements clear'
 $('rimGap').textContent=mm(D.rim);$('patchGap').textContent=mm(D.patch);$('flatGap').textContent=mm(F.d*(1-D.effective))
 $('edge').textContent=mm(2*a);$('tips').textContent=mm(4*a);$('area').textContent=round(2*sqrt(2)*a*a*W*W,W<10?6:2)+' mm²';$('clear').textContent=mm(F.d*(1-D.ratio))
 for(const b of document.querySelectorAll('[data-angle]'))b.classList.toggle('active',abs(+b.dataset.angle-angle)<.0001)
 for(const b of document.querySelectorAll('[data-size]'))b.classList.toggle('active',abs(+b.dataset.size-D.s)<1e-6)
}
function stats(){
 const m=$('fit').value,s=scale()
 function entry(key){
   if(detect(0)[key]>=-1e-12)return 0
   if(detect(30)[key]<=1e-12)return 30
   let l=0,r=30
   for(let i=0;i<48;i++){const x=(l+r)/2;if(detect(x)[key]>0)r=x;else l=x}
   return (l+r)/2
 }
 const rim=m==='contact'?30*(1-G.intervals(s).coverage):30
 const patch=m==='contact'?entry('patch'):30
 schedule={rim,patch}
 $('band').textContent='Rim '+round((30-rim)/.3,2)+'%  ·  Filled '+round((30-patch)/.3,2)+'%'
 $('window').textContent=rim>=30?'No positive rim window':rim<1e-9?'Rim open through the turn':'Rim '+round(rim,3)+'° – '+round(60-rim,3)+'°  ·  repeats every 60°'
}
function chart(){
 const {b,w,h}=ctx('timeline'),x=t=>52+(w-68)*t/360
 for(const [i,k] of ['rim','patch'].entries()){
    const y=14+i*23,c=i?amber:pink
    text(b,0,y+4,i?'Filled':'Rim',c,12)
    b.fillStyle='#233548';b.fillRect(x(0),y-6,x(360)-x(0),12)
    const l=schedule[k]
    for(let j=0;j<6;j++)if(l<30){
      b.fillStyle=c;b.fillRect(x(60*j+l),y-6,max(1,x(60-l)-x(l)),12)
    }
 }
 for(let k=0;k<=360;k+=60)text(b,x(k),64,k+'°',muted,11,'center')
 path(b,[[x(angle),1],[x(angle),47]],white,1.6)
}
function update(){
 if(tab===2)return phase()
 if(tab===1)return track()
 const d=reading(angle);draw(d);cut(d);measure(d);chart()
}
function save(blob,name){
 const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name;a.click()
 setTimeout(()=>URL.revokeObjectURL(a.href),1500)
}
function scan(){
 const W=width(),lines=['turn_deg,fit,panel_width_mm,s,cube_edge_mm,flat_inner_clearance_mm,rim_reach_mm,filled_reach_mm,rims_per_panel,rim_crossings_per_panel,filled_open']
 for(let i=0;i<3600;i++){
  const d=detect(i/10)
  lines.push([i/10,$('fit').value,W,d.s,2*d.R*W/sqrt(3),W*(1-d.effective)*F.d,W*d.rim,W*d.patch,d.count,d.count*2,+(d.patch>1e-12)].join(','))
 }
 save(new Blob([lines.join('\n')+'\n'],{type:'text/csv'}),'Rhombic-'+$('fit').value+'-'+scale()+'.csv')
}
function phase(){
 const {b,w,h}=ctx('angles'),q=+$('axis').value,mode=$('mode').value,a=q+25,c=(mode==='both'?q:mode==='one'?0:-q)-25
 for(const [i,theta] of [a,c].entries()){
    const x=w*(.26+.48*i),y=h*.45,r=min(w*.20,h*.34),col=i?amber:green
    ring(b,[x,y],r,'#456377','#091421');text(b,x,h-9,(i?'Face B   ':'Face A   ')+theta+'°',col,13,'center')
    for(let j=0;j<12;j++)path(b,[1,.90].map(s=>[x+r*s*sin(j*PI/6),y-r*s*cos(j*PI/6)]),'#4f6d81')
    const pt=t=>[x+r*.83*cos(t*rad),y-r*.83*sin(t*rad)]
    path(b,[[x,y],pt(i?-25:25)],'#7f97aa',1.5,null,[3,4]);path(b,[[x,y],pt(theta)],col,3)
    ring(b,pt(theta),5,null,col);ring(b,[x,y],3,null,white)
 }
 $('phaseAngle').textContent=q+'°'
 $('phaseOut').textContent='D = '+(G.mod(a-c+180)-180)+'°    ·    change '+(G.mod(a-c-50+180)-180)+'°'
 $('pairRows').innerHTML=Object.entries({own:'Original',both90:'Both +90°',first90:'First only +90°',opposed90:'Opposite turns',otherSame:'Other clock, same sign',otherMatched:'Other clock, matched counters'}).map(([k,v])=>'<tr><td>'+v+'</td><td>'+evidence.pairs[k]+' / 512</td></tr>').join('')
 $('returnsTable').innerHTML=Object.entries({own:'Original',own90:'Both +90°',vary:'Varying common turn',oneFace90:'First only +90°',other:'Neighbour',matched:'Neighbour aligned once',offset47:'Offset 47',matched47:'Offset 47 aligned once'}).map(([k,v])=>{
    const scores=evidence.traces[$('cohort').value+'_'+$('scope').value+'_'+k]
    return '<tr><td>'+v+'</td>'+scores.map((x,i)=>'<td>'+(k.startsWith('matched')&&i===1?'—':x.toLocaleString('en-US'))+'</td>').join('')+'</tr>'
 }).join('')
}
let tick=157,fa=125,fe=34,follow=false,live=false
const trace=evidence.events,routeName=(s,j)=>s?(s>0?'Upper ':'Lower ')+'ABC'[j]:'—'
const center=(j,s)=>middle(Flight.gaps[+(s>0)][j].map(i=>mesh.vertices[i]))
const polar=(a,r,z=0)=>[cos(a*rad)*r,sin(a*rad)*r,z]
function hands(b,x,y,r,j,t){
    const letter='ABC'[j]
    ring(b,[x,y],r+3,'#2d526c','#0c1826f0')
    for(let m=0;m<15;m++){
       const a=τ*m/15
       path(b,[.82,.92].map(z=>[x+r*z*sin(a),y-r*z*cos(a)]),'#486278')
    }
    for(const [k,col] of [[0,amber],[1,green]]){
       const R=r*(k?.67:1)
       ring(b,[x,y],R,col+'9a',null)
       for(let i=max(0,t-14);i<=t;i++){
          const f=trace[i];if(!f.side||(k?G.mod(f.j+f.spin,3):f.j)!==j)continue
          const a=τ*(tick-i+(k?+$('slip').value:0))/15,pt=[x+R*sin(a),y-R*cos(a)]
          path(b,[[x+R*.48*sin(a),y-R*.48*cos(a)],pt],col,1.5)
          ring(b,pt,r>30?3:2,follow&&i===142?white:null,col)
       }
    }
    ring(b,[x,y],r*.36,null,'#0e1926')
    text(b,x,y+4,letter,white,r>30?13:11,'center')
}
function register(t){
 const prior=Array.from({length:min(t+1,+$('history').value)},(_,u)=>Array.from({length:15},(_,a)=>trace[t-u-15+a]))
 const marks=prior[0]
 const val=+$('slip').value
 const fits=Array.from({length:15},(_,s)=>prior.every(marks=>marks.every((v,i)=>{
   const f=marks[(i+s)%15]
   if(!v?.side)return !f?.side
   return f?.side&&v.j!==G.mod(f.j+f.spin,3)
 })))
 const n=fits.filter(Boolean).length
 $('possible').textContent=n+' / 15';$('slipN').textContent=val+(val===1?' tick':' ticks')
 $('diagnosis').textContent=(!fits[val]?'Conflict detected.':n===1?'Only this offset fits.':val?'This wrong offset also fits.':'Aligned, with alternatives.')+' '+(marks[0]?.side?'Flight #'+(t-15)+' is due now.':'No flight due.')
}
function track(){
 const {b,w,h}=ctx('flow'),to=project(w,h,fa,fe,min(w,h)*.36),t=Math.floor(tick),ev=trace[t]
 register(t)
 const line=(pts,...args)=>path(b,pts.map(to),...args)
 for(let k=0;k<12;k++){
    const a=30*k
    line(run(48,u=>polar(a,Flight.R+Flight.r*cos(τ*u),Flight.r*sin(τ*u))),'#243b51')
 }
 for(let k=0;k<8;k++)line(run(100,u=>polar(360*u,Flight.R+Flight.r*cos(τ*k/8),Flight.r*sin(τ*k/8))),'#24374b')
 for(const p of F.panels)for(const s of [1,.84])line([...p.pts,p.pts[0]].map(q=>mul(q,s)),s===1?'#739dde8f':'#5accac60',1)
 const L=M.geometry(F,'contact',.84,(30+30*tick)%360).layers[0]
 if($('showHull').checked)for(const f of faces){
   const pts=poly(L,f);line([...pts,pts[0]],'#65e7cd70',1)
 }
 for(let j=0;j<3;j++){
    const a=Flight.az(j),pin=polar(a,1/sqrt(3)),inside=mul(pin,.84),panel=F.panels[j]
    const hits=[...L.points,...M.I.flatMap(k=>[tip(L,0,k),tip(L,7,k)])].filter(x=>abs(dot(panel.n,x)-panel.dist)<1e-9)
    if(hits.length&&$('showHull').checked)line([middle(hits),pin],'#ffc381aa',1.6)
    for(const s of [-1,1]){
      const g=center(j,s)
      line([pin,g,inside],'#8fb3cf80',1.3,null,[3,3]);ring(b,to(g),2.8,null,blue)
    }
    ring(b,to(inside),4,'#10202e',green);ring(b,to(pin),4,'#10202e',amber)
    const [xx,yy]=to(polar(a,1.34))
    const r=min(25,w/21),x=clip(xx,r+5,w-r-5),y=clip(yy,r+6,h-r-6)
    path(b,[to(pin),[x,y]],'#b1cee097',1,null,[3,4])
    hands(b,x,y,r,j,t)
 }
 for(let i=max(0,t-14);i<=t;i++){
    const f=trace[i];if(!f.side)continue
    const age=(tick-i)/15,pt=Flight.path(f,age),highlight=follow?i===142:i===t||i===t-14
    const c=follow&&i===142?white:age>.72?green:age<.28?amber:blue
    line(run(36,u=>Flight.path(f,u)),highlight?'#bbcede90':'#6688ab43',1.2)
    line(run(16,u=>Flight.path(f,age*u)),highlight?c:c+'94',highlight?2.5:1.4)
    ring(b,to(pt),highlight?6:4,'#0b121c',c)
    if(highlight){const [x,y]=to(pt);text(b,x+9,y-6,'#'+i,c,13)}
 }
 if(ev.arrivalSide){
   const pt=center(ev.arrivalJ,ev.arrivalSide),v=to(pt)
   if(ev.inReach)line([pt,mul(polar(Flight.az(ev.arrivalJ),1/sqrt(3)),.84)],green,3)
   ring(b,v,9,ev.inReach?green:pink,'#0d1929',2)
   text(b,v[0]+12,v[1]+15,'#'+ev.launchTick,ev.inReach?green:pink,13)
 }
 text(b,13,h-14,'Drag to orbit  ·  15 ticks in flight')
 $('time').value=tick;$('tick').textContent='Tick '+t;$('depart').textContent=routeName(ev.side,ev.j)
 $('due').textContent=routeName(ev.arrivalSide,ev.arrivalJ)+(ev.arrivalSide?'  #'+ev.launchTick:'')
 $('verdict').textContent=ev.verdict;$('verdict').className=ev.verdict==='received'?'green':ev.verdict==='none'?'':'rose'
 $('flying').textContent=ev.flying;$('flip').textContent=ev.meeting?'Reversed':'Held'
 $('story').textContent='At 142, a packet leaves lower A. At 157, it reaches upper C and passes. Upper C also launches another packet on that tick. The pole flips before this new launch.'
 const s=ctx('pins')
 for(let j=0;j<3;j++){
   const x=s.w*(j+.5)/3,y=49,r=min(s.w/7.5,39)
   hands(s.b,x,y,r,j,t)
   text(s.b,x-12,y+r+28,ev['out'+'ABC'[j]],amber,14,'center')
   text(s.b,x+12,y+r+28,ev['in'+'ABC'[j]],green,14,'center')
 }
}
function stop(){
 running=false;live=false
 $('go').textContent='▶ Play';$('play').textContent='▶ Play'
}
function animate(now){
 const dt=min(.06,(now-last)/1000);last=now
 if(running){angle=G.mod(angle+dt*+$('speed').value);update()}
 if(live){
   tick+=dt*+$('rate').value
   if(tick>239||follow&&tick>=157){tick=follow?157:239;stop()}
   track()
 }
 if(running||live)requestAnimationFrame(animate)
}
function start(flight){
 if(running||live){stop();return}
 if(flight){live=true;if(tick>=239)tick=0;$('go').textContent='Ⅱ Pause'}
 else{running=true;$('play').textContent='Ⅱ Pause'}
 last=performance.now();requestAnimationFrame(animate)
}
function pose(v){
 view=v;zoom=1;az=134;el=20
 for(const b of document.querySelectorAll('[data-view]'))b.setAttribute('aria-pressed',String(v===b.dataset.view))
}
function jump(t){stop();follow=false;tick=clip(t,0,239);track()}
function show(n){
 stop();tab=n
 ;['geo','track','phase'].forEach((k,i)=>{$(k).hidden=i!==n;$(['showGeo','showTrack','showPair'][i]).setAttribute('aria-pressed',String(i===n))})
 update()
}
$('showGeo').onclick=()=>show(0);$('showTrack').onclick=()=>show(1);$('showPair').onclick=()=>show(2)
$('go').onclick=()=>{follow=false;start(true)}
$('play').onclick=()=>start(false)
$('focus').onclick=()=>{jump(142);follow=true;start(true)}
$('time').oninput=()=>jump(+$('time').value)
$('next').onclick=()=>jump(Math.floor(tick)+1);$('back').onclick=()=>jump(Math.ceil(tick)-1)
function flightPose(top){fa=top?90:125;fe=top?90:34;$('flyTop').setAttribute('aria-pressed',String(top));$('fly3').setAttribute('aria-pressed',String(!top));track()}
$('flyTop').onclick=()=>flightPose(true);$('fly3').onclick=()=>flightPose(false)
function clicks(key,fn){for(const b of document.querySelectorAll('[data-'+key+']'))b.onclick=()=>fn(b.dataset[key])}
clicks('view',v=>{pose(v);update()});clicks('angle',t=>{stop();angle=+t;update()})
clicks('size',v=>{$('scale').value=v;stats();update()});clicks('time',v=>jump(+v))
clicks('q',v=>{$('axis').value=v;phase()})
for(const k of ['scale','fit','width'])$(k).oninput=()=>{stats();update()}
$('width').onchange=()=>{$('width').value=width();update()}
for(const k of ['panel','shell','rhomb','cube','lens','inside','tetra','mode','axis','cohort','scope','showHull','slip','history'])$(k).oninput=update
$('dial').oninput=()=>{stop();angle=+$('dial').value;update()}
$('reset').onclick=()=>{pose('orbit');update()}
$('defaults').onclick=()=>{stop();angle=30;$('fit').value='contact';$('width').value=100;$('scale').value=.84;stats();update()}
$('csv').onclick=scan;$('save').onclick=()=>$('space').toBlob(blob=>save(blob,'Rhombi-'+round(angle,2)+'.png'))
function magnify(x){zoom=clip(zoom*x,.55,3.8);update()}
$('minus').onclick=()=>magnify(.85);$('plus').onclick=()=>magnify(1/.85)
$('space').onwheel=e=>{e.preventDefault();magnify(Math.exp(-e.deltaY*.0012))}
for(const k of ['space','flow','timeline']){
 const c=$(k)
 function seek(e){const r=c.getBoundingClientRect();stop();angle=clip(360*(e.clientX-r.left-52)/(r.width-68),0,360);update()}
 c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY];if(k==='timeline')seek(e)}
 c.onpointermove=e=>{
   if(!drag||!c.hasPointerCapture(e.pointerId))return
   if(k==='timeline')return seek(e)
   const x=(drag[0]-e.clientX)*.45,y=(e.clientY-drag[1])*.45;drag=[e.clientX,e.clientY]
   if(k==='flow'){fa+=x;fe=clip(fe+y,-89,89);$('flyTop').setAttribute('aria-pressed','false');$('fly3').setAttribute('aria-pressed','true')}
   else{
      if(view!=='orbit'){
        const a=view==='top'?90:150+120*(+$('panel').value),tilt=view==='top'?89:0,z=zoom;pose('orbit');az=a;el=tilt;zoom=z
      }
      az+=x;el=clip(el+y,-89,89)
   }
   update()
 }
 c.onlostpointercapture=()=>{drag=null}
}
window.addEventListener('resize',update)
const launchScale=Number(new URLSearchParams(location.search).get('scale'))
if(launchScale>=.5&&launchScale<=.99)$('scale').value=launchScale
stats();show(location.hash==='#pins'?1:location.hash==='#phase'?2:0)
