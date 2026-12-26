<!doctype html>
<html lang="en">
<head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Passing the rhythm · NGI 13</title>
<style>
*{box-sizing:border-box}body{--mist:#a5b7c9;--blue:#83bcff;--ink:#e5effd;--gold:#ffb47b;--aqua:#62e7d1;--line:#23364a;--base:#0f1b29;margin:0;background:#080f19;color:var(--ink);font:14px/1.52 system-ui,sans-serif}main{max-width:1390px;margin:auto;padding:0 3% 30px}header,nav,.line,.choices,.controls,.r,.flow{display:flex;align-items:center;justify-content:space-between;gap:14px}header{height:65px;border-bottom:1px solid var(--line);font-size:16px}header i,a{color:var(--aqua);font-style:normal}a{font-size:13px;text-underline-offset:4px}nav{margin:24px 0 18px}h1,h2,p,h3{margin:0}h1{font-size:clamp(25px,3vw,34px);line-height:1.1;letter-spacing:-1px;margin-bottom:8px}h2{font-size:18px}h3{font-size:14px}p,small{color:var(--mist)}small{font-size:12px}.cap{color:var(--aqua);font-size:11px;font-weight:650;letter-spacing:1.5px;text-transform:uppercase}button,select{background:#0a1421;border:1px solid #2d4257;cursor:pointer;color:#d5e3f4;font:600 13px system-ui;min-height:35px;padding:6px 13px;border-radius:7px}button.on{color:#061925;background:var(--aqua);border-color:transparent}button:hover,select:hover{border-color:var(--aqua)}button:focus-visible,select:focus-visible,input:focus-visible{outline:2px solid var(--gold)}.controls{background:#0f1b29;border:1px solid var(--line);border-radius:14px;padding:12px 16px;margin-bottom:14px;flex-wrap:wrap}.controls label{display:flex;gap:10px;align-items:center}select{font-variant-numeric:tabular-nums}.choices{justify-content:start;gap:6px}.choices button{flex:1;white-space:nowrap}
.grid{display:grid;grid-template-columns:minmax(0,1fr) 365px;gap:15px}.card{background:var(--base);border-radius:15px;overflow:hidden;border:1px solid var(--line);min-width:0}.pane{padding:16px 20px}.pane+.pane{border-top:1px solid var(--line)}
.left{display:flex;flex-direction:column}.sky{position:relative;background:radial-gradient(circle at 25% 52%,#142d41,transparent 46%),radial-gradient(circle at 75% 52%,#222843,transparent 46%),#0a1420;min-height:365px;flex:1}
canvas{display:block;width:100%;height:100%;position:absolute;inset:0;touch-action:none;cursor:grab}canvas:active{cursor:grabbing}.legend{display:flex;justify-content:space-between;align-items:center;position:absolute;z-index:2;bottom:12px;left:18px;right:18px;font-size:12px;color:var(--mist);pointer-events:none}.legend b{font-weight:600}.blue{color:var(--blue)}.gold{color:var(--gold)}.mint{color:var(--aqua)}.mono{font:14px Consolas,monospace}.muted{color:var(--mist)}.rowspace{margin-top:10px}.number{font:500 23px/1.4 Consolas,monospace}.stage{padding:12px 18px;border-block:1px solid var(--line)}.flow{font-size:12px;gap:9px;flex-wrap:wrap}.flow strong{font-weight:600}.flow em{color:#536e8b;font-style:normal}.flow span{white-space:nowrap}
input{accent-color:var(--aqua);cursor:pointer;min-width:25px}.seek{flex:1;width:30px}.r{gap:9px}.r button{min-width:63px}
#pulse{display:grid;grid-template-columns:repeat(6,1fr);gap:6px;align-items:end;margin:14px 0 11px;height:57px}.pill{border-radius:4px;background:#263e57;text-align:center;color:#ccdeef;font:13px Consolas,monospace;display:grid;align-items:end;padding:0 0 5px}.pill:nth-child(n+4){background:#30415b;color:#d2c9ff}#caption{min-height:39px}aside p{font-size:13px;margin-top:8px}.summary{display:flex;justify-content:space-between;gap:10px;align-items:end}.summary strong{font:500 26px Consolas,monospace;letter-spacing:-.6px;color:var(--aqua)}
table{border-collapse:collapse;width:100%;font-size:13px}td,th{padding:7px 5px;text-align:right}th{color:var(--mist);font-weight:500;font-size:12px}td{border-top:1px solid var(--line);font-family:Consolas,monospace}td:first-child,th:first-child{text-align:left}.cell{width:23%}.meter{display:block;width:100%;background:#27364a;height:4px;border-radius:3px;margin-top:4px}.meter i{display:block;height:100%;border-radius:3px}
.hi{color:var(--gold)}.values{font:13px Consolas,monospace;color:var(--mist)}.values div{padding:4px 0;display:flex;align-items:center;justify-content:space-between}.values span{font-family:system-ui;font-size:13px}details{margin-top:16px}summary{font-weight:600;cursor:pointer}.notes{display:grid;grid-template-columns:repeat(3,1fr);gap:24px;font-size:13px;margin-top:14px}.notes p{margin-top:7px}footer{margin-top:20px}
@media(max-width:1050px){.grid{grid-template-columns:minmax(0,1fr) 325px}.legend{font-size:11px}.pane{padding:14px}.flow{justify-content:start}.sky{min-height:330px}.choices button{padding:6px 9px}}
@media(max-width:880px){.grid{grid-template-columns:1fr}.sky{min-height:320px}aside{display:grid;grid-template-columns:1fr 1fr}aside .pane:last-child{grid-column:1/-1}.notes{grid-template-columns:1fr;gap:14px}.controls{gap:9px;justify-content:start}.legend{left:12px;right:12px}nav{flex-wrap:wrap}}
@media(max-width:610px){main{padding:0 10px 20px}header{height:52px;font-size:14px}nav{margin:16px 4px}nav p{font-size:13px}nav .choices{width:100%}.controls{padding:10px}.controls label{width:100%;justify-content:space-between}.controls .choices{width:100%}.grid{gap:12px}.sky{min-height:253px}aside{display:block}.legend{justify-content:center}.legend span:last-child{display:none}.stage{padding:10px}.r{gap:5px}.pane{padding:12px}.flow{font-size:11px}.flow em{display:none}.flow span{white-space:normal}.line{gap:8px;flex-wrap:wrap}th,td{font-size:11px;padding:7px 1px}.cap{font-size:10px}button,select{font-size:12px;padding:6px 9px}.values span{font-size:13px}#phase{display:none}}
</style></head>
<body><main>
<header><b><i>△</i> &nbsp; TriOcta Lab &nbsp; <span class="cap">NGI 13</span></b><a href="README.md">Research report ↗</a></header>
<nav><div><h1>Passing the rhythm</h1><p>Can one clock teach another where to spend its time?</p></div><div class="choices"><button id="before">Immediate</button><button id="after" class="on">4,096 updates later</button></div></nav>
<div class="controls"><label>Favorite · 50% <select id="fav"><option value="0">Outer 3</option><option value="1">Outer 10</option><option value="2">Outer 0</option></select></label>
<div class="choices"><button id="cw"></button><button id="ccw"></button></div>
<label>History <input id="hist" min="0" max="31" value="0" type="range"><span id="index" class="mono"></span></label><button id="next">Next ›</button></div>
<div class="grid">
<div class="card left"><div class="sky"><canvas id="sky" aria-label="Teacher and receiver shell motion with three labeled routes"></canvas>
<div class="legend"><span><b class="blue">●</b> Outer &nbsp; <b class="gold">●</b> Inner &nbsp; <b class="mint">━</b> Open to I1</span><span>Drag to orbit both clocks</span></div></div>
<div class="stage"><div class="flow"><span>6 orientation pulses</span><em>→</em><span>3 timing pulses</span><em>→</em><strong class="mint" id="cut"></strong><em>→</em><span>Fresh messages</span></div>
<div class="r rowspace"><button class="on" id="play">Pause</button><input id="seek" type="range" min="0" max="10000" value="0" class="seek" aria-label="Registered replay time"><span class="mono" id="phase"></span><button id="reset">View ↺</button></div></div>
<div class="pane"><div class="line"><h2>Where the time went</h2><small>One turn · aligned replay</small></div>
<table class="rowspace"><thead><tr><th>Route</th><th>Demand</th><th>Pulse ticks</th><th class="cell">Teacher</th><th class="cell">Receiver</th></tr></thead><tbody id="dwell"></tbody></table>
<small>The teacher is replayed alongside the receiver for comparison. It sends nothing after the lesson.</small></div></div>
<aside class="card">
<div class="pane"><div class="line"><b class="cap">01 &nbsp; Find the bearing</b><a href="orientation/README.md">NGI 09 ↗</a></div>
<div id="pulse"></div><div class="line"><b id="pose"></b><small id="id"></small></div>
<p id="caption"></p>
<label class="line rowspace">Replay start <select id="start"><option value="-1">Recorded run</option></select></label></div>
<div class="pane"><div class="line"><b class="cap">02 &nbsp; Copy the motion</b><span class="mono" id="drift"></span></div>
<div class="values rowspace" id="coeff"></div>
<p id="choice"></p>
</div>
<div class="pane"><div class="line"><b class="cap">03 &nbsp; Deliver new bits</b><small>192 histories</small></div>
<div class="choices rowspace"><button id="stable" class="on">Same demand</button><button id="switch">After swap</button></div>
<div class="summary rowspace"><strong id="rate"></strong><small id="basis"></small></div>
<div class="values rowspace" id="rates"></div><p id="status"></p>
</div>
</aside></div>
<details class="card pane" open><summary>How to read this experiment</summary><div class="notes">
<div><b>Keep the favorite fixed</b><p>Swap which route gets 45%. These are different training histories. Neither the hidden shares nor a target motion are supplied to the timing learner.</p></div>
<div><b>Change the starting sector</b><p>Six introductory pulses identify the orientation under a shared registration convention. Without them, the timing burst admits three equally valid rotations. Half the starting positions split a pulse across the turn boundary.</p></div>
<div><b>Watch for stale knowledge</b><p>The swap changes requests halfway through a stream. The optional guard uses recent route requests to pause a stale preference. The stored lesson survives. No correctness feedback reaches the clock.</p></div></div></details>
<footer class="line"><small>Local simulation · One spring · No native kernel changes</small><a href="methods.md">Methods &amp; controls ↗</a><a href="relay_summary.csv">Delivery scores ↗</a></footer>
</main>
<script>
/*CORE*/
const DATA=/*DATA*/
const G=instrument(DATA),C=clock(),$=id=>document.getElementById(id),{rad,mod}=G
const {sin,cos,PI,hypot}=Math,T=PI*2,blue='#85bfff',amber='#ffb373',mint='#73f4da',purple='#c8b4ff'
const put=(id,x)=>$(id).textContent=x,pct=x=>(100*x).toFixed(2)+'%',name=i=>'O'+DATA.ids[i]
const row=(s,v)=>'<div><span>'+s+'</span><b>'+v+'</b></div>'
let dir=1,after=true,kind='stable',active=!matchMedia('(prefers-reduced-motion: reduce)').matches,t=.185,last=0,yaw=-18,tilt=35,r,q
for(const [j,[n,d]] of DATA.examples[0].checks.entries())$('start').add(new Option('Sector '+n+' · '+(d>0?'forward':'reverse'),j))
const shares=v=>DATA.arcs.map(a=>a.width/T+sin(a.width/2)/PI*(v[0]*a.e[0]+v[1]*a.e[1]))
function durations(d,col){return '<td>'+pct(d)+'<span class="meter"><i style="width:'+Math.min(100,400*d)+'%;background:'+col+'"></i></span></td>'}
function controls(){
 const f=+$('fav').value,idx=+$('hist').value,z=+$('start').value
 r=DATA.examples.filter(x=>x.f===f&&x.d===dir)[idx]
 const [n,d,info,nums,u,v]=z<0?[r.sector,r.sense,r.header.join(' '),r.ticks.join(' '),...r.w]:r.checks[z]
 const h=info.split(' ').map(Number),ticks=nums.split(' ').map(Number)
 const duty=shares([u,v]),order=[f,(f+dir+3)%3,(f-dir+3)%3]
 const measured=[0,1].map(i=>2*PI*ticks.reduce((s,n,j)=>s+n*DATA.arcs[j].e[i],0)/(1080*sin(DATA.arcs[0].width/2)))
 q=after?[u,v]:measured.map(x=>x/Math.max(1,hypot(...measured)/.75))
 put('cw','45% to '+name((f+1)%3));put('ccw','45% to '+name((f+2)%3))
 $('cw').classList.toggle('on',dir===1);$('ccw').classList.toggle('on',dir===-1)
 put('index',(idx+1)+'/32');put('id','Teacher '+(r.h+1))
 put('cut',after?'4,096 free updates':'Before the wait')
 $('before').classList.toggle('on',!after);$('after').classList.toggle('on',after)
 $('pulse').innerHTML=h.map(x=>'<div class="pill" style="height:'+(18+.34*x)+'px">'+x+'</div>').join('')
 put('pose','Sector '+n+' · '+(d>0?'forward':'reverse'))
 put('caption','Each column gives a measured pulse in ticks. '+((n+(d<0?1:0))%2?'The receiver rejoined an opening across both ends of the turn.':'The lesson started in a closed gap.'))
 const display=x=>x.map(n=>n.toFixed(3)).join(' , ')
 put('drift','Δ '+hypot(u-r.teacher[0],v-r.teacher[1]).toFixed(4))
 $('coeff').innerHTML=row('Teacher',display(r.teacher))+row(after?'Held copy':'Immediate copy',display(q))
 put('choice',name(order[1])+' gets '+pct(duty[order[1]])+' of a turn. '+name(order[2])+' gets '+pct(duty[order[2]])+'. '+(after?'The two added triads ran without the teacher.':'This is the write-time preference, rounded to three decimals.'))
 $('dwell').innerHTML=order.map((k,i)=>'<tr><td class="'+(i===0?'hi':'')+'">'+name(k)+' ↔ I1</td><td>'+[50,45,5][i]+'%</td><td>'+ticks[k]+'</td>'+durations(r.td[k],blue)+durations(duty[k],mint)+'</tr>').join('')
 draw()
}
function results(){
 const arr=DATA.models.filter(a=>a.kind===kind),fixed=kind==='stable',score=p=>pct(arr.find(a=>a.policy===p)[fixed?'acc':'late'])
 $('stable').classList.toggle('on',fixed);$('switch').classList.toggle('on',!fixed)
 put('basis',fixed?'Held copy · 230,400 bits':'Held copy · last 115,200 bits')
 put('rate',score('copy'))
 $('rates').innerHTML=row('Uniform',score('uniform'))+(fixed?row('Favor longest',score('longest'))+row('Avoid shortest',score('avoid'))+row('Blocked spring',score('blocked')):row('Pause stale copies',score('watch')))
 put('status',fixed?'All scores use the recorded orientations after the wait. The shortest opening proved a useful clue.':'The two secondary demands swap after bit 600. Requests alone help the clock detect that its old preference is stale.')
}
const canvas=$('sky'),g=canvas.getContext('2d')
function draw(){
 const w=canvas.clientWidth,h=canvas.clientHeight,s=Math.min(2,devicePixelRatio||1)
 if(canvas.width!==Math.round(w*s)||canvas.height!==Math.round(h*s)){canvas.width=Math.round(w*s);canvas.height=Math.round(h*s)}
 g.setTransform(s,0,0,s,0,0);g.clearRect(0,0,w,h)
 const small=w<560,R=Math.min(w*.208,h*.35),cy=h*.535
 function line(a,b,c,alpha=1,l=1){
  g.beginPath();g.moveTo(...a.slice(0,2));g.lineTo(...b.slice(0,2));g.lineWidth=l;g.strokeStyle=c;g.globalAlpha=alpha;g.stroke();g.globalAlpha=1
 }
 function dot(p,d,color){g.beginPath();g.arc(p[0],p[1],d,0,T);g.fillStyle=color;g.fill()}
 function say(str,x,y,col,font){g.textAlign='center';g.fillStyle=col;g.font=font;g.fillText(str,x,y)}
 for(const [j,v] of [r.teacher,q].entries()){
  const cx=w*(.25+.5*j),a=C.phase(t,v),P=G.sites(a/rad,.885),ang=yaw*rad-.5*a,z=tilt*rad
  const project=([x,y,h])=>{
   const xx=cos(ang)*x-sin(ang)*y,yy=sin(ang)*x+cos(ang)*y
   return [cx+R*1.4*xx,cy-R*1.4*(cos(z)*h+sin(z)*yy),h*sin(z)-yy*cos(z)]
  }
  const p=P.map(project)
  say(j?(after?'B  /  AFTER 4,096':'B  /  IMMEDIATE'):'A  /  TEACHER',cx,25,j?mint:blue,'bold '+(small?10:12)+'px system-ui')
  const sel=DATA.arcs.findIndex(z=>a>z.l&&a<z.h)
  say(sel<0?'Between openings':name(sel)+' ↔ I1  ·  open',cx,45,sel<0?'#9aafc8':mint,(small?10:12)+'px Consolas,monospace')
  g.lineWidth=1;g.strokeStyle='#37516a';g.beginPath();g.arc(cx,cy,R,0,T);g.stroke()
  for(let k=0;k<60;k++){
    const x=k*T/60,l=R-(k%5?3:6)
    line([cx+cos(x)*l,cy+sin(x)*l],[cx+cos(x)*R,cy+sin(x)*R],'#55789b',.7)
  }
  for(const arc of DATA.arcs){
    g.lineWidth=3;g.strokeStyle=DATA.arcs[sel]===arc?mint:'#517c91';g.beginPath();g.arc(cx,cy,R,arc.l-PI/2,arc.h-PI/2);g.stroke()
  }
  dot([cx+R*sin(a),cy-R*cos(a)],4,'white')
  for(const o of [0,18]){
   for(const f of G.faces){g.beginPath();for(const i of f)g.lineTo(...p[i+o].slice(0,2));g.closePath();g.fillStyle=o?'#ffbf7810':'#75c7ff0f';g.fill()}
   for(const [i,k] of G.edges)line(p[i+o],p[k+o],o?amber:blue,.76+.15*(p[i+o][2]+p[k+o][2]),small?1:1.55)
  }
  p.forEach((pt,k)=>dot(pt,small?1.55:2.4,k===36?'white':k<18?blue:amber))
  if(sel>=0){
    const pt=p[DATA.ids[sel]],to=p[19];g.shadowBlur=12;g.shadowColor=mint;line(pt,to,mint,1,3);dot(pt,4,mint);dot(to,4,mint);g.shadowBlur=0
  }
  if(w>570)for(const [id,k] of DATA.ids.entries()){
    const x=p[k],dx=x[0]-cx,dy=x[1]-cy,n=hypot(dx,dy)||1
    g.shadowColor='#061224';g.shadowBlur=3
    say('O'+k,x[0]+14*dx/n,x[1]+14*dy/n+4,id===sel?mint:'#d3e6fa','bold 11px Consolas,monospace');g.shadowBlur=0
  }
 }
 $('seek').value=Math.round(t*10000)
 put('phase',Math.floor(t*360)%360+' / 360')
}
function play(a){active=a;put('play',active?'Pause':'Play')}
$('play').onclick=()=>play(!active)
$('seek').oninput=()=>{play(false);t=+$('seek').value/10000;draw()}
$('next').onclick=()=>{$('hist').value=(+$('hist').value+1)%32;controls()}
$('hist').oninput=controls
$('fav').onchange=controls
$('start').onchange=controls
$('cw').onclick=()=>{dir=1;controls()}
$('ccw').onclick=()=>{dir=-1;controls()}
$('after').onclick=()=>{after=true;controls()}
$('before').onclick=()=>{after=false;controls()}
for(const m of ['stable','switch'])$(m).onclick=()=>{kind=m;results()}
$('reset').onclick=()=>{yaw=-18;tilt=35;draw()}
let point=null
canvas.onpointerdown=e=>{point=[e.clientX,e.clientY];canvas.setPointerCapture(e.pointerId)}
canvas.onpointermove=e=>{if(point){yaw+=(e.clientX-point[0])*.65;tilt=Math.min(90,Math.max(-90,tilt+(e.clientY-point[1])*.6));point=[e.clientX,e.clientY];draw()}}
canvas.onlostpointercapture=()=>{point=null}
function frame(ts){
 if(last&&active&&!document.hidden){t=(t+Math.min(60,ts-last)/13000)%1;draw()}
 last=ts;requestAnimationFrame(frame)
}
controls();results();play(active);requestAnimationFrame(frame);window.onresize=draw
</script></body></html>
