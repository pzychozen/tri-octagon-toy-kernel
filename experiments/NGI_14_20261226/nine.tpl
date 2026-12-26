<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Two lessons, one clock · NGI 14</title>
<style>
*{box-sizing:border-box}
:root{--ink:#f0f5fc;--muted:#a3b5ca;--mint:#56e4c2;--orange:#ffbd77;--blue:#9eafff;--line:#273950;--pink:#ffa8ba;--paper:#101d2b;--mono:Consolas,'Courier New',monospace}
body{margin:0;background:#08111c;color:var(--ink);font:15px/1.5 'Segoe UI',Arial,sans-serif}
main,nav{width:min(1180px,94%);margin:auto}
header{border-bottom:1px solid var(--line);background:#0c1723}
nav,.row,.line{display:flex;align-items:center;justify-content:space-between;gap:10px}
nav{height:56px}nav strong{font-size:18px;letter-spacing:-.5px}
nav span{display:flex;align-items:center;gap:11px}
a{color:var(--mint);text-decoration:none}a:hover{text-decoration:underline}
em{font-style:normal;color:var(--mint)}small,.label{font:12px/1.4 var(--mono);letter-spacing:1.25px;text-transform:uppercase;color:var(--muted)}
h1{font-size:clamp(29px,3vw,41px);letter-spacing:-1.5px;line-height:1.15;margin:0 0 7px}
h2{font-size:18px;line-height:1.3;margin:0;letter-spacing:-.25px}p{margin:5px 0;color:var(--muted)}
.hero{padding:25px 0 22px;align-items:flex-end}
.wrap{display:grid;grid-template-columns:1.36fr 1fr;gap:16px}
section{border:1px solid var(--line);background:var(--paper);border-radius:17px;padding:20px;min-width:0}
button,select{line-height:1.3;font-family:inherit;font-size:14px;font-weight:600;color:var(--ink);border:1px solid #354b63;border-radius:9px;background:#162639;cursor:pointer;padding:10px 14px}
select{background:#142235;padding-right:8px}
button:hover,select:hover{border-color:var(--mint);background:#203649}button:focus-visible,select:focus-visible{outline:2px solid var(--orange);outline-offset:3px}
.primary{color:#09201d;background:var(--mint);border-color:var(--mint)}.primary:hover{background:#8cedd6}
#stage{padding:0;background:radial-gradient(ellipse at 48% 40%,#18374a 0,#0d1b2c 54%,#0e1927);display:flex;flex-direction:column}
#stage .row{padding:16px 19px 0}
#clock{width:100%;max-height:412px;min-height:310px;display:block;margin:auto}
svg text{font-family:var(--mono);fill:var(--muted);text-anchor:middle;dominant-baseline:central}
#ticks{color:var(--mint);font:14px var(--mono)}
.key{display:flex;justify-content:center;gap:21px;color:#c8d6e7;font-size:13px}
.key span:before{content:"";background:var(--c);display:inline-block;height:8px;width:8px;border-radius:50%;margin-right:6px}
.actions,.toggles{display:flex;gap:8px;flex-wrap:wrap}.actions{margin:16px 18px 18px}
.actions button,.toggles button{flex:1;white-space:nowrap}.actions .primary{flex:2}
.grid{display:grid;grid-template-columns:43px repeat(3,1fr);gap:6px;align-items:center;text-align:center;margin:12px 0 15px}
.grid div{font:14px var(--mono);color:var(--orange)}.grid div:nth-child(n+5){color:var(--mint)}
.grid button{height:49px;background:#0c1724;padding:6px;white-space:nowrap;font:16px var(--mono);border-color:#293d56;position:relative}
.grid button:hover{background:#192f40}
.grid button[aria-pressed=true]{background:#153a3b;border-color:var(--mint);box-shadow:inset 0 0 0 1px #56e4c227;color:white}
.grid button[aria-pressed=true]:after{content:"";border-radius:50%;position:absolute;top:6px;right:6px;background:var(--mint);width:5px;height:5px}
#explain{font-size:14px;min-height:43px}
#readout{display:flex;align-items:center;gap:16px;background:#0a1521;border:1px solid #233850;border-radius:11px;padding:12px 15px}
#readout b{font:24px var(--mono);display:block}.mint{color:var(--mint)}.orange{color:var(--orange)}
#verdict{font-size:13px;margin-left:auto;text-align:right;max-width:42%;line-height:1.35}
.good{color:var(--mint)}.bad{color:var(--pink)}
.line{font:13px var(--mono);color:var(--muted);padding:11px 0;border-bottom:1px solid var(--line)}
.line b{color:var(--ink);font-weight:normal}
#faults{padding:13px 0 8px}#faults h2{font-size:15px}
.toggles button{font-size:13px;padding:9px 8px}
#note{font-size:13px;margin-top:9px}
.below{margin:16px 0;display:grid;grid-template-columns:1.36fr 1fr;gap:16px}
.below p{font-size:14px}
.bar{display:grid;align-items:center;grid-template-columns:142px 1fr 69px;gap:10px;font-size:14px;padding:6px 0}
.bar b{font:15px var(--mono);text-align:right}.bar i{height:8px;border-radius:2px;background:#273950}.bar u{display:block;border-radius:2px;height:100%;background:var(--blue)}
.bar:first-child u{background:var(--mint)}.bar:last-child u{background:var(--orange)}
#bars{margin-top:14px}.below p+p{margin-top:13px}
footer{font-size:13px;color:var(--muted);padding:3px 0 36px}
@media(max-width:920px){.wrap,.below{grid-template-columns:1fr}main,nav{width:min(670px,94%)}.hero{align-items:flex-start;flex-direction:column}select{width:100%}#clock{min-height:0}.hero{padding:18px 0}.key{gap:10px}.grid button{font-size:13px;padding:2px}.toggles{display:grid;grid-template-columns:1fr 1fr}section{padding:15px}#readout{gap:10px}.bar{grid-template-columns:123px 1fr 65px}.actions button{padding:10px;font-size:13px}nav small{display:none}.key span{font-size:12px}.line{font-size:12px}}
</style></head>
<body>
<header><nav><span><svg width="29" height="32" viewBox="-16 -17 32 34"><path stroke="#56e4c2" fill="none" stroke-width="1.6" d="M0-16 12-11 15 2 10 11 0 16-10 11-15 2-12-11Z M0 16V0L12-11M0 0-12-11"/><path fill="none" stroke="#ffbd77" d="M0 8 9-6H-9Z"/></svg><strong>TriOcta <em>Lab</em></strong><small> / &nbsp; NGI 14</small></span><a href="README.md">Research notes ↗</a></nav></header>
<main><div class="row hero"><div><h1>Two lessons, one clock</h1><p>Store two openings to avoid in seven occupied triads. See what survives when the reference moves.</p></div><select id="mode" aria-label="Storage method"><option value="mixed">Phase + counter</option><option value="bridge">Relative phase + counter</option><option value="phases">Two phase groups</option><option value="counters">Two counter differences</option><option value="checked">Two counters + phase check</option></select></div>
<div class="wrap"><section id="stage"><div class="row"><h2>Receiver</h2><span id="ticks"></span></div>
<svg role="img" aria-label="Three outer counters and phase hands of all seven receiver faces" viewBox="0 0 552 404" id="clock"></svg>
<div class="key"><span style="--c:var(--mint)">Outer phases</span><span style="--c:var(--orange)">Inner phases</span><span style="--c:var(--blue)">Counters 2, 3, 6</span></div>
<div class="actions"><button id="play">▶ Run</button><button id="step">+1 tick</button><button id="hold" class="primary">Advance 4,096</button><button id="reset">Reset</button></div>
</section>
<section><div class="row"><h2>Write a pair</h2><small><span class="mint">A ↓</span> &nbsp; <span class="orange">B →</span></small></div>
<p id="explain"></p><div id="matrix" class="grid"></div>
<div id="readout" aria-live="polite"><div><small>Read A</small><b id="a" class="mint"></b></div><div><small>Read B</small><b id="b" class="orange"></b></div><strong id="verdict"></strong></div>
<div class="line"><span>Five old gaps · max shift</span><b id="err"></b></div>
<div class="line"><span>Face 3 · signed product J</span><b id="product"></b></div>
<div class="row" id="faults"><h2>Disturb the stored state</h2><small>Fault test</small></div>
<div class="toggles"><button id="turn">Outer +120°</button><button id="all">All +120°</button><button id="lag">Counter 2 +4</button><button id="together">Both at once</button></div>
<p id="note"></p></section></div>
<div class="below"><section><div class="row"><h2 id="question">Does the second lesson help?</h2><small id="testname">Sign accuracy</small></div>
<p id="experiment">Fresh packet tests with an external cue selecting A or B. Bars start at zero.</p>
<div id="bars"></div><p id="caption"></p></section>
<section><h2>What the clock can see</h2><p>The hands rotate together within each group. Their five internal angles can stay intact even when a lesson changes.</p>
<p>The outer rings track counters 2, 3 and 6. Moving a counter by four ticks preserves its drive. Reading the difference requires access to the counters themselves.</p>
<p>Try <em>Two counters + phase check</em>. A single slip triggers a refusal. Reset, then try both slips together.</p></section></div>
<footer>Historical Research 042 · local simulation · accumulators clamped to zero. Changing storage starts a fresh receiver. Reset rewrites the selected pair. The target is used only to grade readouts after a write.</footer></main>
<script>
'use strict'
const list=(n,cb)=>Array.from({length:n},(_,i)=>cb(i)),sum=a=>a.reduce((s,x)=>s+x,0),TAU=2*Math.PI
const assert=x=>{if(!x)throw Error('Invalid or ambiguous register')}
/*ENGINE*/
const initial=/*SEED*/,scores=/*SCORES*/
const $=id=>document.getElementById(id),labels=['O3','O10','O0']
const desc={bridge:'A compares face 3 with face 1. B uses counters 2 and 3. Try turning all seven faces together.',mixed:'A turns the three outer faces together. B shifts counter 2 relative to counter 3.',
 phases:'A turns the outer group. B turns the inner group. Both use fixed reference directions.',
 counters:'A uses counters 6 and 3. B uses 2 and 3. Phase is left alone.',
 checked:'Two counter differences store the pair. The outer phase checks their sum modulo three.'}
let word=[0,1],mode='mixed',f,time=0,timer=null
const old=gaps(initial),baseJ=P.J(initial[3])
const mint='#56e4c2',amber='#ffbd77',lav='#9eafff'
const pos=(r,t)=>[-r*Math.sin(t),-r*Math.cos(t)]
const text=(x,y,s,c,size)=>'<text x="'+x+'" y="'+y+'" style="fill:'+c+';font-size:'+size+'px">'+s+'</text>'
const ring=(x,y,r,s,w=1,c='none')=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" stroke="'+s+'" stroke-width="'+w+'" fill="'+c+'"/>'
const line=([x,y],[a,b],c,w,op=1)=>'<path d="M'+x+' '+y+' L'+a+' '+b+'" stroke="'+c+'" opacity="'+op+'" stroke-width="'+w+'" stroke-linecap="round"/>'
function dial(){
 let svg='<g transform="translate(276 202)">'
 for(let i=0;i<12;i++){
  let theta=-i*TAU/12
  svg+=line(pos(127,theta),pos(175,theta),'#344b62',1,.7)+text(...pos(189,theta),i,'#9eadc8',13)
 }
 for(let j=0;j<3;j++){
   const r=140+15*j,i=[2,3,6][j],ang=-f[i].counter*TAU/12
   svg+=ring(0,0,r,'#435877',1.2)+ring(...pos(r,ang),8,lav,1,'#abbcff')+text(...pos(r,ang),i,'#061222',12)
   const t=third*j
   svg+=line(pos(12,t+third/2),pos(114,t+third/2),'#8cbad2',1,.5)
   svg+=text(...pos(114,t),labels[j],'#dce9f9',14)
 }
 for(const r of [62,94,127])svg+=ring(0,0,r,'#344b62')
 for(const group of [outer,[0,1,4,5]]){
  const c=group===outer?mint:amber,r=group===outer?94:62
  const pts=group.map(i=>pos(r,P.angle(f[i])))
  svg+='<polygon points="'+pts.map(p=>p.join(',')).join(' ')+'" fill="'+c+'" fill-opacity=".055" stroke="'+c+'" stroke-opacity=".52"/>'
  group.forEach((i,j)=>{
   const a=(i===1||i===3)
   svg+=line([0,0],pts[j],c,a?3:1.2,a?1:.64)+ring(...pts[j],a?6:3.5,c,1,a?c:'#0f1f2c')
  })
 }
 svg+=ring(0,0,5,'#c2f1ff',1.5,'#0a111c')
 for(const [x,items,c] of [[-226,outer,mint],[226,[0,1,4,5],amber]]){
   svg+=text(x,-54,x<0?'OUTER':'INNER',c,13)
   items.forEach((i,j)=>{svg+=text(x,-26+23*j,i+'  '+Math.round(mod(P.angle(f[i])*360/TAU,360))%360+'°',i===3||i===1?c:'#b2c1d3',13)})
 }
 $('clock').innerHTML=svg+'</g>'
}
function bridgeLabel(){
 const angle=P.angle(f[3])-P.angle(f[1])
 const powers=trits.map(i=>2+2*Math.cos(angle-i*third))
 return powers.indexOf(Math.max(...powers))
}
function paint(reason){
 const got=mode==='bridge'?[bridgeLabel(),branch(f,2)]:read(f,mode),ok=got&&got.every((v,i)=>v===word[i])
 $('a').textContent=got?labels[got[0]]:'—';$('b').textContent=got?labels[got[1]]:'—'
 $('verdict').textContent=!got?'Check failed · refuse':ok?'Pair intact':'Wrong pair accepted'
 $('verdict').className=ok?'good':'bad'
 $('ticks').textContent=time.toLocaleString('en-US')+' updates'
 const err=drift(old,f)
 $('err').textContent=err<1e-12?'< 10⁻¹² rad':err.toExponential(2)+' rad'
 $('product').textContent=baseJ.toFixed(4)+' → '+P.J(f[3]).toFixed(4)
 if(reason)$('note').textContent=reason
 $('explain').textContent=desc[mode]
 dial()
}
function evidence(){
 if(mode==='bridge'){
   $('bars').innerHTML=[['Relative phase',1152],['Fixed reference',409]].map(([k,n])=>'<div class="bar"><span>'+k+'</span><i><u style="width:'+100*n/1152+'%"></u></i><b>'+n+'</b></div>').join('')
   $('question').textContent='Can both lessons survive a common turn?'
   $('testname').textContent='Pairs intact'
   $('experiment').textContent='Two successive transmissions and two unknown rotations. Each method had 1,152 trials.'
   $('caption').textContent='A separate inner turn of 120° defeated every relative read. These are pair retrievals after 4,096 disconnected updates.'
   return
 }
 $('question').textContent='Does the second lesson help?'
 $('testname').textContent='Sign accuracy'
 $('experiment').textContent='Fresh packet tests with an external cue selecting A or B. Bars start at zero.'
 const same=word[0]===word[1],g=same?'same':'different'
 $('bars').innerHTML=[[mode,'Two lessons'],['one','A for both'],['uniform','Uniform'],['swapped','Reversed cue']].map(([k,title])=>{
  const r=scores.find(s=>s.group===g&&s.name===k)
  const percent=(100*r.accuracy).toFixed(2)+'%'
  return '<div class="bar"><span>'+title+'</span><i><u style="width:'+percent+'"></u></i><b>'+percent+'</b></div>'
 }).join('')
 $('caption').textContent=same?'115,200 messages pooled over equal pairs. One lesson sufficed.':'230,400 messages pooled over unequal pairs. Both contexts shared a favorite. The two less popular openings traded places.'
}
function play(on){
 if(timer)clearInterval(timer);timer=null
 if(on)timer=setInterval(()=>advance(1),285)
 $('play').textContent=on?'Ⅱ Pause':'▶ Run'
}
function advance(n){hold(f,n);time+=n;paint(n===4096?'Only the seven local triads evolved. The decoder receives their current state.':null)}
function setPair(pair,fresh=false){
 play(false);word=pair
 if(fresh){f=copy(initial);time=0}
 if(mode==='bridge'){rotate(f,third*(pair[0]-bridgeLabel()));setBranch(f,2,pair[1])}
 else write(f,mode,pair)
 for(const b of $('matrix').querySelectorAll('button'))b.setAttribute('aria-pressed',String(b.dataset.id===pair.join('')))
 evidence();paint('The highlighted pair is the requested write. The readout uses the current faces alone.')
}
function fault(a,b){
 play(false)
 if(a)rotate(f,third)
 if(b)f[2].counter=mod(f[2].counter+4,12)
 paint(a&&b?'The phase and the second counter moved together. Their changes agree even in checked mode.':a?'A common outer turn leaves the five old gaps intact. A fixed reference can still move to another sector.':'Counter 2 moved by four. Its drive repeats while its difference from counter 3 changes.')
}
$('matrix').innerHTML='<div></div>'+labels.map(s=>'<div>'+s+'</div>').join('')+labels.map((x,i)=>'<div>'+x+'</div>'+labels.map((y,j)=>'<button aria-label="A '+x+', B '+y+'" data-id="'+i+j+'">'+x+' · '+y+'</button>').join('')).join('')
$('matrix').onclick=e=>{if(e.target.dataset.id)setPair([...e.target.dataset.id].map(Number))}
$('reset').onclick=()=>setPair(word,true)
$('step').onclick=()=>{play(false);advance(1)}
$('hold').onclick=()=>{play(false);advance(4096)}
$('turn').onclick=()=>fault(true,false)
$('all').onclick=()=>{play(false);rotate(f,third,[0,1,2,3,4,5,6]);paint('Every face moved by the same amount. Their relative angles stayed fixed.')}
$('lag').onclick=()=>fault(false,true)
$('together').onclick=()=>fault(true,true)
$('play').onclick=()=>play(!timer)
$('mode').onchange=()=>{mode=$('mode').value;setPair(word,true)}
setPair(word,true)
</script></body></html>
