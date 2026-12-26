<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>The 37-point clock · NGI 12</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#080f18;color:#ebf3ff;font:14px/1.55 system-ui, sans-serif;--mint:#64e1ce;--blue:#78baff;--peach:#ffb272;--pink:#ff90b9;--line:#243549;--low:#a3b5cb;--base:#101b29}
main,header{max-width:1420px;margin:auto;padding:0 3.5%}header,nav,.row,.pairlabels,section,.end{display:flex;align-items:center;justify-content:space-between;gap:12px}header{height:64px;border-bottom:1px solid var(--line)}header b{font-size:16px}header i{color:var(--mint);font-style:normal}a{color:var(--mint);text-underline-offset:4px}header a{font-size:13px;text-decoration:none}h1,h2,h3,p{margin:0}h1{font-size:clamp(25px,3vw,36px);letter-spacing:-1.1px;line-height:1.1}
h2{font-size:19px;letter-spacing:-.3px}p,summary{color:var(--low)}nav{margin:25px 0 20px}.small,.metric label,.legend{font-size:12px;color:var(--low)}.cap{font:600 11px/1.4 system-ui;letter-spacing:1.5px;text-transform:uppercase;color:var(--mint)}nav p{margin-top:8px}
button,select{color:#c5d4e4;background:#0c1622;cursor:pointer;border:1px solid var(--line);border-radius:8px;font:600 13px system-ui;min-height:36px;padding:6px 12px}button:hover,select:hover{color:white;border-color:#7692b2}button:focus-visible,select:focus-visible,input:focus-visible{outline:2px solid var(--peach)}.on,.on:hover{color:#071723;background:var(--mint);border-color:var(--mint)}
.tabs{display:flex;align-items:stretch;background:#0b1522;border:1px solid var(--line);border-radius:10px;padding:3px;gap:3px}.tabs button{flex:1;background:transparent;border:0;white-space:nowrap}.tabs button.on{color:var(--mint);background:#203749}
.grid{display:grid;grid-template-columns:minmax(0,1fr) minmax(350px,33%);gap:16px}.card{background:var(--base);border:1px solid var(--line);border-radius:16px;overflow:hidden;min-width:0}
.viewport{position:relative;min-height:0;flex:auto;display:flex;align-items:center;justify-content:center;background:radial-gradient(ellipse at 50% 50%,#172e42,#0a1421 79%)}#sky{display:block;width:100%;height:100%;position:absolute;inset:0;touch-action:none;cursor:grab}#sky:active{cursor:grabbing}.stage{display:flex;flex-direction:column}.hud,.mode,.drag,.legend{position:absolute;z-index:1}.hud{top:21px;left:20px;pointer-events:none}.hud b{display:block;font:500 25px/1.5 ui-monospace,Consolas,monospace}.mode{top:16px;right:16px}.mode button{font-size:12px;min-height:31px}.legend{bottom:18px;left:20px;display:flex;gap:14px}.legend b{margin-right:5px}.drag{right:16px;bottom:18px;color:var(--low);font-size:12px}
.ribbon{padding:11px 20px 16px;border-top:1px solid var(--line)}#strip{display:block;width:100%;height:70px;cursor:pointer;touch-action:none}input{min-width:30px;accent-color:var(--mint);cursor:pointer}.seek{flex:auto;width:12px}
aside>div{padding:17px 20px;border-bottom:1px solid var(--line)}aside>div:last-child{border:0}.metric{flex:1}.metric b{display:block;font:500 24px/1.4 ui-monospace,Consolas,monospace;letter-spacing:-1px}aside p{font-size:13px;line-height:1.55}#badge{border:1px solid currentColor;color:var(--mint);border-radius:6px;font-size:11px;font-weight:700;padding:2px 8px;letter-spacing:.6px}#choose{display:grid;grid-template-columns:1fr 1fr;gap:7px;margin:12px 0}.bar{height:6px;background:#253649;border-radius:8px;margin:6px 0 10px;overflow:hidden}.bar>i{display:block;height:100%;background:var(--mint);transition:width .22s}.rows{margin-top:10px;font:13px ui-monospace,Consolas,monospace}.rows>div:not(.bar){display:flex;justify-content:space-between}.mt{margin-top:12px}.blue{color:var(--blue)}.orange{color:var(--peach)}.mint{color:var(--mint)}
details{margin:16px 0 26px;padding:16px 22px}summary{cursor:pointer;font-size:14px;color:#d3e1f4;font-weight:600}.info{display:grid;grid-template-columns:1fr 1fr 1fr;gap:25px;font-size:13px;margin-top:18px}.info b{display:block;margin-bottom:5px}.end{margin:14px 0 30px}.end a{font-size:13px}#tick{width:55px;font-family:Consolas,monospace}#motion{min-width:77px}#sample{width:44%}#label{font-variant-numeric:tabular-nums}.hide{display:none}
@media(min-width:901px){.viewport{min-height:440px}}@media(max-width:1050px){.drag{display:none}nav{align-items:flex-start;flex-direction:column}}@media(max-width:900px){.grid{grid-template-columns:1fr}.viewport{height:clamp(370px,66vw,480px)}.info{grid-template-columns:1fr}.tabs{max-width:100%}aside{display:grid;grid-template-columns:1fr 1fr}aside>div{border:1px solid var(--line)}aside>div:last-child{grid-column:1/-1}}@media(max-width:660px){aside{display:block}.cap{letter-spacing:1.1px}.tabs button{padding:6px 8px;font-size:12px}header{height:54px}header b{font-size:14px}nav{margin:18px 0 12px}.legend{font-size:10px;bottom:10px;left:12px;gap:10px}.ribbon{padding:10px}.row{gap:7px}.mode{right:10px;top:12px}.mode button{padding:5px 7px}.hud{top:12px;left:12px}.hud b{font-size:20px}.hud .small{font-size:10px}.viewport{height:365px}.end{flex-wrap:wrap}select{padding:4px 6px}.info{gap:10px}.small{font-size:11px}}
</style>
</head>
<body>
<header><b><i>△</i> &nbsp; TriOcta Lab &nbsp; <span class="cap">NGI 12</span></b><a href="README.md">Research notes ↗</a></header>
<main>
<nav><div><h1>The 37-point clock</h1><p>Two folded shells, one center. Watch the time each pair gets.</p></div>
<div class="tabs"><button id="ball" class="on">All 666 pairs</button><button id="near">Nearest partners</button><button id="old">Shared turn</button></div></nav>
<div class="grid">
<div class="card stage">
<div class="viewport">
<canvas id="sky" aria-label="Rotating, folded Tri-Octagons and eligible pairs"></canvas>
<div class="hud"><div id="title" class="cap">Relative turn</div><b id="theta"></b><div class="small" id="ratio"></div><div class="small" id="live"></div></div>
<div class="mode"><button id="top">Axial view</button> <button id="home">Reset view</button></div>
<div class="legend"><span><b class="blue">●</b>Outer</span><span><b class="orange">●</b>Inner</span><span><b class="mint">━</b>Open</span><span><b style="color:#ff90b9">┄</b>Blocked</span></div>
<div class="drag">Drag to orbit</div>
</div>
<div class="ribbon"><div class="row"><b id="stripTitle">Open times</b><span class="small">One turn · equal time per pixel</span></div>
<canvas id="strip" aria-label="Open time of each of three partners"></canvas>
<div class="row"><button id="motion" class="on">Pause</button><input class="seek" id="seek" type="range" min="0" max="10000" value="1700" aria-label="Time within the turn">
<select id="rate" aria-label="Turn speed"><option value="36">Slow</option><option value="16" selected>1×</option><option value="8">2×</option></select>
<button id="reverse" title="Reverse playback">↺</button></div></div>
</div>
<aside class="card">
<div>
<div class="row"><span id="test" class="cap">Empty diameter test</span><span id="badge">OPEN</span></div>
<div class="row mt"><h2 id="target">Outer 3 ↔ Inner 1</h2><button id="jump">Show pair</button></div>
<p id="desc" class="mt"></p>
<div class="row mt"><div class="metric"><label>Open per turn</label><b id="open" class="mint"></b></div><div class="metric"><label>Angle covered</label><b id="width"></b></div><div class="metric"><label>Open now</label><b id="count"></b></div></div>
</div>
<div><div class="row"><b id="choiceTitle">Use the learned rhythm</b><span id="label" class="small"></span></div>
<div id="choose"></div>
<div class="row" id="trial"><label class="small" for="sample">Preparation</label><input type="range" min="0" max="511" value="0" id="sample"><button id="next">Next ›</button></div>
<p class="mt" id="explain"></p>
</div>
<div><div class="row"><b id="costTitle">Time per partner</b><span class="small">Full revolution</span></div>
<div id="bars" class="rows"></div>
<div class="row mt"><label class="small">Draw connections</label><select id="filter"><option value="cross">Between shells</option><option value="diff">The 216</option><option value="same">The 108</option><option value="all">All open</option><option value="focus">Featured only</option></select></div>
</div>
</aside>
</div>
<details class="card" open><summary>What to watch for</summary>
<div class="info"><div><b>01 &nbsp; Try Size only</b><p>At constant speed, feedback changes the way the inner shell shrinks. The highlighted connection can stay clear across a wider angle. Reverse the resize phase to see the opposite effect.</p></div>
<div><b>02 &nbsp; Switch to Nearest partners</b><p>Every vertex on one shell lies at the same radius. Resizing cannot reorder partners here. Choose the second request to move time to a different group.</p></div>
<div><b>03 &nbsp; Compare Shared turn</b><p>Both shells move as one assembly in the earlier Lab. Normalized distances remain fixed. Its separate cube arc gate opens six times. The two independent shell motions here are experimental.</p></div></div></details>
<div class="end"><span class="small">Local replay · 512 preparations · no native state changes</span><a href="methods.md">Methods and controls ↗</a><a href="resize_summary.csv">Download results ↗</a></div>
</main>
<script>
/*CORE*/
const data=/*REPLAY*/
const G=instrument(data),C=clock(),$=id=>document.getElementById(id),{rad,mod}=G
const {cos,sin,hypot,PI}=Math,TAU=2*PI,blue='#75beff',amber='#ffb273',mint='#60f2d6',pink='#ff90b9',fog='#b7c9dd'
let mode='ball',arm=5,running=!matchMedia('(prefers-reduced-motion: reduce)').matches,dir=1,tau=.19,yaw=-17,tilt=32,last=0
let focus=3,inner=1,timing=[0,0],growth=[0,0],bias=0,windows=[],other=[3,10,0],same=false
function text(id,s){$(id).textContent=s}
const percent=x=>(x*100).toFixed(2)+'%'
function b(t){return mode==='near'||same?.84:.885+bias+.14*(growth[0]*cos(t*rad)+growth[1]*sin(t*rad))}
function valid(t,i){
 const p=G.sites(t,b(t)),k=inner+18
 if(mode==='near')return G.nearest(t).top.includes(18*i+inner)
 for(let n=0;n<37;n++)if(n!==i&&n!==k&&G.dot(G.sub(p[n],p[i]),G.sub(p[n],p[k]))<=1e-11)return false
 return true
}
function interval(i){
 const center=G.group[i]*120-(mode==='near'?0:45)
 if(same)return {left:0,right:0,width:0}
 function edge(sign){
   let lo=0,hi=80
   for(let n=0;n<36;n++){
     let z=(lo+hi)/2
     if(valid(center+sign*z,i))lo=z;else hi=z
   }
   return center+lo*sign
 }
 const a=edge(-1),h=edge(1)
 return {left:C.time(a*rad,timing),right:C.time(h*rad,timing),width:h-a}
}
function config(keep=true){
 const h=+$('sample').value,prev=C.phase(tau,timing)
 const learned=data.resize[h],first=data.nearest[2*h],second=data.nearest[2*h+1]
 same=mode==='old';inner=mode==='near'?0:1;focus=mode==='near'&&arm>=2?10:3
 timing=[0,0];growth=[0,0];bias=0
 let choices,explain
 if(mode==='ball'){
  choices=['Uniform','Time only','Size only','Reverse size','Time + size','Equal budget']
  if([1,4,5].includes(arm))timing=learned
  if([2,3,4,5].includes(arm)){
    const f=arm===5?1/(1+hypot(...learned)/2):arm===3?-1:1
    growth=learned.map(x=>x*f)
    if(arm===5)bias=-.07*f*hypot(...learned)**2
  }
  explain=['The shell shrinks to fit the turn. Its starting ratio is 0.885. No feedback changes the motion.',
  'The clock has learned when to slow down. The physical opening angle stays the same.',
  'Apply the same preference to size at a steady speed. Only the geometric opening changes.',
  'Negating the size adjustment narrows the window. The average width is preserved.',
  'Both adjustments align with one pair. Mean width in time increases by '+percent(.07*hypot(...learned)**2/.885)+'.',
  'Retain the learned speed and reduce the size adjustment to preserve time-averaged width and the full turn period.'][arm]
  text('test','Empty diameter test')
  text('desc','A pair opens when the sphere with its link as diameter contains no other site, including on the surface.')
 }else if(mode==='near'){
   choices=['Uniform','Learn O3','Ask O10','Relearn O10']
   timing=arm===3?second:arm?first:[0,0]
   explain=['Each 120° shift brings a different seam to the same position. All three have equal time.',
   'The first 24 turns rewarded Outer 3. The learned rhythm shortens the other two windows.',
   'Now ask for Outer 10 while keeping the old rhythm. The previous lesson costs useful time.',
   'After 24 more turns the clock slows down for Outer 10. Watch what happens to Outer 3.'][arm]
   text('test','Reciprocal nearest')
   text('desc','Two vertices open when each is a closest point to the other across shells. All tied choices are included.')
 }else{
   choices=['Together']
   text('test','Shared shell motion')
   text('desc','Both shells follow the earlier counter-turn with shared resizing. The 666-pair test stays fixed at 69 open. The cube arcs are a separate observation.')
   explain='The cube angle controls the original resize law. The shell ratio stays 0.84. No relative angle develops and the selected cross-group pair never opens.'
 }
 if(keep)tau=C.time(prev,timing)
 text('title',same?'Cube turn':'Relative turn')
 text('target','Outer '+focus+' ↔ Inner '+inner)
 text('choiceTitle',same?'Previous Lab motion':'Use the learned rhythm')
 text('label',same?'':(h+1)+' / 512')
 text('explain',explain)
 $('trial').style.display=same?'none':'flex'
 $('jump').disabled=same
 $('jump').style.visibility=same?'hidden':'visible'
 $('choose').innerHTML=choices.map((x,i)=>'<button class="'+(i===arm?'on':'')+'">'+x+'</button>').join('')
 Array.from($('choose').children).forEach((el,i)=>el.onclick=()=>{arm=i;config()})
 for(const id of ['near','ball','old'])$(id).classList.toggle('on',mode===id)
 windows=other.map(interval)
 const chosen=windows[other.indexOf(focus)]
 text('width',chosen.width.toFixed(1)+'°');text('open',percent(chosen.right-chosen.left))
 $('bars').innerHTML=windows.map((w,j)=>{
   const pct=percent(w.right-w.left),selected=other[j]===focus
   return '<div><span style="color:'+(selected?mint:fog)+'">O'+other[j]+' ↔ I'+inner+'</span><span>'+pct+'</span></div><div title="Scale from 0 to 100 percent" class="bar"><i style="background:'+(selected?mint:blue)+';width:'+pct+'"></i></div>'
 }).join('')
 draw()
}
function brush(id){
 const el=$(id),g=el.getContext('2d'),w=el.clientWidth,h=el.clientHeight,s=Math.min(2,devicePixelRatio||1)
 if(el.width!==Math.round(w*s)||el.height!==Math.round(h*s)){el.width=Math.round(w*s);el.height=Math.round(h*s)}
 g.setTransform(s,0,0,s,0,0);g.clearRect(0,0,w,h)
 return {g,w,h}
}
function strip(){
 const {g,w,h}=brush('strip'),span=w-46
 g.font='11px Consolas, monospace';g.textBaseline='middle'
 windows.forEach(({left,right},i)=>{
   const y=i*20+12,selected=other[i]===focus
   g.fillStyle='#213449';g.fillRect(44,y-4,span,8)
   g.fillStyle=selected?mint:blue;g.fillText('O'+other[i],2,y)
   for(let n=-1;n<=1;n++){
    const a=Math.max(0,left+n),b=Math.min(1,right+n)
    if(a<b)g.fillRect(44+span*a,y-4,span*(b-a),8)
   }
 })
 g.fillStyle='#fcf7de';g.fillRect(44+span*tau,2,1.5,h-7)
}
function draw(){
 const {g,w,h}=brush('sky'),a=C.phase(tau,timing)/rad,t=same?0:a,m=same?Math.sqrt(cos((mod(a+30,60)-30)*rad)):1
 const P=G.sites(t,b(t)),n=mode==='near'?G.nearest(t).top.map(k=>[Math.floor(k/18),18+k%18]):G.ball(P).open
 const active=n.some(([i,j])=>i===focus&&j===inner+18)
 const countDiff=n.filter(([i,j])=>i<18&&j>=18&&j<36&&G.group[i]!==G.group[j-18]).length
 text('theta',a.toFixed(1)+'°');text('ratio','Inner / outer  '+G.width(t,b(t)).toFixed(3))
 text('live',countDiff+' of 216 open');text('count',n.length+'')
 text('badge',active?'OPEN':'BLOCKED');$('badge').style.color=active?mint:pink
 const y=(yaw-a*.5)*rad,z=tilt*rad,S=Math.min(w*.68,h*.65),cx=w/2,cy=h*.525
 const project=([x,v,j])=>{
    const l=cos(y)*x-sin(y)*v,r=sin(y)*x+cos(y)*v
    return [cx+S*m*l,cy-S*m*(j*cos(z)+r*sin(z)),j*sin(z)-r*cos(z)]
 }
 const p=P.map(project)
 function line(a,b,c,opacity=1,size=1){
   g.globalAlpha=opacity;g.lineWidth=size;g.strokeStyle=c;g.beginPath();g.moveTo(...a.slice(0,2));g.lineTo(...b.slice(0,2));g.stroke();g.globalAlpha=1
 }
 function dot(a,r,c){g.fillStyle=c;g.beginPath();g.arc(a[0],a[1],r,0,TAU);g.fill()}
 for(const rr of [.68,.71,.93]){
   g.beginPath();g.ellipse(cx,cy,rr*S,rr*S,0,0,TAU);g.strokeStyle='rgba(91,152,190,.10)';g.stroke()
 }
 for(let i=0;i<90;i++){
   const u=(i*4-90)*rad,r=i%5===0?.675:.695
   line([cx+.71*S*cos(u),cy+.71*S*sin(u)],[cx+r*S*cos(u),cy+r*S*sin(u)],'#537799',.45)
 }
 const pin=(a-90)*rad
 dot([cx+S*.71*cos(pin),cy+S*.71*sin(pin)],3,mint)
 const polys=[0,18].flatMap(q=>G.faces.map(f=>({q,v:f.map(i=>p[i+q])})))
 const depth=f=>f.v.reduce((s,x)=>s+x[2],0)
 for(const f of polys.sort((a,b)=>depth(a)-depth(b))){
   g.beginPath();for(const [x,y] of f.v)g.lineTo(x,y);g.closePath();g.fillStyle=f.q?'#efa95b11':'#529bed0d';g.fill()
 }
 const filter=$('filter').value
 for(const [i,j] of n){
   const between=i<18&&j>=18&&j<36,diff=between&&G.group[i]!==G.group[j-18]
   if(filter==='all'||(filter==='cross'&&between)||(filter==='diff'&&diff)||(filter==='same'&&between&&!diff))
    line(p[i],p[j],between?mint:'#c1cbff',between?.46:.24,1)
 }
 for(const q of [0,18])for(const [i,j] of G.edges){
   const l=p[i+q],r=p[j+q],c=q?amber:blue
   line(l,r,c,.75+.18*(l[2]+r[2]),q?1.8:1.5)
 }
 p.forEach((v,i)=>dot(v,i===36?3:2.8,i===36?'#ffffff':i<18?blue:amber))
 const f=p[focus],to=p[inner+18]
 g.setLineDash(active?[]:[5,5]);g.shadowColor=active?mint:pink;g.shadowBlur=active?12:4
 line(f,to,active?mint:pink,1,active?3.6:2.3);g.setLineDash([]);g.shadowBlur=0
 if(active)dot(f.map((x,i)=>x+(to[i]-x)*.5),3,'#fff')
 for(const [v,name,col,other] of [[f,'O'+focus,blue,to],[to,'I'+inner,amber,f]]){
    dot(v,6,col);dot(v,3,'#fff')
    const x=v[0]+(v[0]<other[0]?-39:9),l=v[1]+(v[1]<other[1]?-25:7)
    g.fillStyle='#091626';g.fillRect(x,l,31,19);g.fillStyle=col;g.textAlign='center';g.font='bold 12px Consolas,monospace';g.fillText(name,x+15,l+14);g.textAlign='left'
 }
 $('seek').value=Math.round(tau*10000)
 strip()
}
function play(v){running=v;text('motion',v?'Pause':'Play')}
function show(){const z=windows[other.indexOf(focus)];tau=mod((z.left+z.right)/2,1);play(false);draw()}
$('jump').onclick=show
$('motion').onclick=()=>play(!running)
$('reverse').onclick=()=>{dir*=-1;text('reverse',dir>0?'↺':'↻');play(true)}
$('sample').oninput=()=>config()
$('next').onclick=()=>{$('sample').value=(+$('sample').value+1)%512;config()}
$('filter').onchange=draw
$('seek').oninput=e=>{play(false);tau=+e.target.value/10000;draw()}
$('strip').onpointerdown=e=>{play(false);tau=Math.min(1,Math.max(0,(e.offsetX-44)/(e.currentTarget.clientWidth-46)));draw()}
$('home').onclick=()=>{yaw=-17;tilt=32;draw()}
$('top').onclick=()=>{yaw=0;tilt=90;draw()}
for(const k of ['ball','old','near'])$(k).onclick=()=>{mode=k;arm=k==='old'?0:k==='ball'?5:1;config(false);if(!same){const z=windows[other.indexOf(focus)];tau=(z.left+z.right)/2;draw()}}
let lastPointer=null
$('sky').onpointerdown=e=>{e.currentTarget.setPointerCapture(e.pointerId);lastPointer=[e.clientX,e.clientY]}
$('sky').onpointermove=e=>{if(!lastPointer)return;yaw+=(e.clientX-lastPointer[0])*.5;tilt=Math.max(-90,Math.min(90,tilt+(e.clientY-lastPointer[1])*.5));lastPointer=[e.clientX,e.clientY];draw()}
$('sky').onlostpointercapture=()=>lastPointer=null
window.addEventListener('resize',draw)
function tick(ts){
 if(running&&last&&!document.hidden){tau=mod(tau+dir*Math.min(64,ts-last)/1000/+$('rate').value,1);draw()}
 last=ts;requestAnimationFrame(tick)
}
config(false);play(running);requestAnimationFrame(tick)
</script>
</body></html>
