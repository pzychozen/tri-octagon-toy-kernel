<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Doubt &amp; memory · NGI 10</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#09131d;color:#e8f2f9;font:15px/1.5 "Segoe UI",system-ui,sans-serif;--dim:#a3b9cb;--teal:#6ae1cb;--amber:#ffc187;--rule:#284053;--pane:#101e2b}
main{width:min(1090px,94%);margin:auto;padding:25px 0 40px}header,.row,.choices,.tape,.pair,.controls,nav{display:flex;align-items:center;gap:12px}header,.row{justify-content:space-between}header{margin-bottom:22px}header strong,small,svg text,.num,th{font:600 12px/1.5 Consolas,monospace;letter-spacing:.07em;text-transform:uppercase}header strong{color:var(--teal);font-size:14px}header span{color:var(--dim);margin-left:8px}button,select{background:#162738;border:1px solid #324b60;color:#e5f3fa;font:inherit;padding:7px 14px;border-radius:7px;cursor:pointer}button:hover,select:hover{border-color:var(--teal)}button[aria-pressed=true],#play{color:#061c20;background:var(--teal);border-color:var(--teal);font-weight:650}
h1{font-size:clamp(27px,3.6vw,39px);letter-spacing:-.035em;line-height:1.1;margin:0 0 10px}h2{font-size:21px;margin:0;letter-spacing:-.015em}p{margin:7px 0;color:var(--dim)}small,.muted,th{color:var(--dim)}.group{margin:18px 0}nav{gap:6px}article,.board{background:var(--pane);border:1px solid var(--rule);border-radius:14px;padding:17px 21px}article{flex:1;min-width:0}article .row{align-items:baseline;flex-wrap:wrap;gap:4px}article h2{color:var(--t)}.pair{align-items:stretch}.pair article:first-child{--t:var(--teal)}.pair article:last-child{--t:var(--amber)}.row b{font-weight:600}.gauge{display:flex;align-items:center;gap:14px;margin:10px 0}.gauge svg{width:46%;max-width:219px}.gauge strong{font-size:22px;line-height:1.25;display:block;margin:1px 0 10px}.gauge section{flex:1}.num,.digit,td{font-variant-numeric:tabular-nums}.num{color:var(--teal);font-size:14px}.digit{font-size:23px;font-weight:600;letter-spacing:-.02em}svg text{fill:var(--dim)}svg .digit{font:600 25px Consolas,monospace;fill:var(--t)}.tape{gap:4px}.tape button{flex:1;padding:5px 0;min-width:0;border:1px solid transparent;color:var(--dim);background:#1c3141;border-radius:5px;font:13px Consolas,monospace}.tape button.y{color:#74e1cb;background:#113936}.tape button.n{color:#ffa6a9;background:#462834}.tape button[aria-current=true]{border-color:#fff;box-shadow:0 0 0 1px #fff}.tape button span{display:block;font-size:16px}.footline{border-top:1px solid var(--rule);margin-top:12px;padding-top:12px;color:var(--dim);font-size:14px}.controls{flex-wrap:wrap}.controls input{flex:1;min-width:92px;accent-color:var(--teal)}#play{min-width:85px}.controls strong{min-width:70px}#caption{margin-top:16px;padding:16px 18px;border-left:3px solid var(--amber);background:#172735;border-radius:0 8px 8px 0}#caption p{color:#c4d7e5;margin:4px 0 0}footer{font-size:13px;color:var(--dim);margin-top:17px}.choices{flex-wrap:wrap;margin:18px 0;gap:12px}.choices label{display:flex;flex-direction:column;gap:5px;color:var(--dim);font-size:14px}.scroll{overflow-x:auto}table{width:100%;border-collapse:collapse;text-align:right;white-space:nowrap}th,td{padding:9px 10px;border-bottom:1px solid var(--rule)}th:first-child,td:first-child{text-align:left}td.hot,.good{color:var(--teal);background:#103735}td.warm{color:var(--amber)}.legend{font-size:13px;margin:11px 0;color:var(--dim)}.board{margin-top:16px}.blue{color:var(--teal)}.board h2{margin-bottom:8px}.board table{font-size:14px}#prices .board{padding:16px}#sectors{display:flex;align-items:center;gap:20px;padding:10px 8px;border-top:1px solid var(--rule)}#sectors svg{flex:none;width:164px}#sectors b{font:600 16px Consolas,monospace;color:var(--teal)}@media(max-width:570px){#sectors{flex-direction:column;gap:4px}}a{color:var(--teal)}
@media(max-width:790px){.pair,header{flex-direction:column;align-items:stretch}nav{flex-wrap:wrap}main{padding-top:17px}.gauge strong{font-size:19px}.gauge{justify-content:center}article,.board{padding:14px}.gauge svg{max-width:180px}.row{flex-wrap:wrap}.controls{gap:7px}.controls input{order:5;min-width:100%}button,select{padding:7px 10px}header{gap:10px;margin-bottom:18px}.tape{gap:3px}.tape button{font-size:12px}.choices label{flex:1}header span{margin-left:0}}[hidden]{display:none!important}
</style></head><body><main>
<header><div><strong>◈ &nbsp;NGI 10</strong> <span>Tri-Octagon &nbsp;/&nbsp; Decision studies</span></div>
<nav aria-label="Workspace"><button aria-pressed="true" data-page="replay">Two clocks</button><button aria-pressed="false" data-page="prices">Check value</button><button aria-pressed="false" data-page="stream">Learning cost</button></nav></header>
<section id="replay">
<h1>Can a clock doubt without forgetting?</h1>
<p>The inner clock keeps its old opinion. The outer clock tries the opposite. Step through one recorded pair, visit by visit.</p>
<div class="controls group"><button id="play">▶ Play</button><button id="prev" aria-label="Previous visit">←</button><button id="next" aria-label="Next visit">→</button><strong id="visit"></strong><input aria-label="Adviser A visit" id="slide" type="range" min="22" max="34" value="27"><button id="check">First trial check</button><button id="end">Verdict</button></div>
<div class="pair"><article id="lasting"></article><article id="branch"></article></div>
<div class="row footline"><div>✓ On time &nbsp; × Late &nbsp; · &nbsp; Each column is a visit to A. Select any column to jump.</div><label>Compare with &nbsp;<select id="world"><option value="brief">Restoration</option><option value="outage">Road closure</option></select></label></div>
<div id="caption" aria-live="polite"></div>
<footer>Seven simulated triads · History 1 · Zero-based A visits · 4,096 free updates after each decision. The dial shows the decoded inner score after the visit. The outer action is the choice made during it. Grading information stays outside the clocks.</footer>
</section>
<section id="prices" hidden><h1>When did a check pay off?</h1>
<p>Randomly buy or skip a check, then compare on-time rates in similar situations. Only the selected road reports an outcome.</p>
<div class="choices">
<label>Adviser A<select id="fork"><option value="brief">Four visits</option><option value="lasting">Lasting reversal</option><option value="outage">Both roads blocked</option><option value="steady">No change</option></select></label>
<label>Inspection accuracy<select id="accuracy"><option value="0.95">95%</option><option value="0.7">70%</option></select></label>
<label>Purse per adviser<select id="budget"><option value="free">Unrestricted</option><option value="fixed">16 checks</option><option value="refill">Replenishing</option></select></label>
<label>Cost per inspection<select id="price"><option>0.035</option><option value="0.1" selected>0.10</option><option value="0.2">0.20</option></select></label>
</div>
<div class="board"><h2 id="trainingTitle"></h2><p>Rows show consecutive surprises. Columns show the magnitude of the current opinion. Teal cells earn more than the price of one check.</p><div class="scroll" id="matrix"></div><p class="legend">Numbers are estimated changes in arrival probability, in percentage points. A dash means no training observations. All 2,048 training histories are separate from the test set.</p><div id="sectors"></div></div>
<div class="board"><h2>Fresh test · 1,024 histories</h2><div class="scroll" id="summary"></div><p class="legend" id="testNote"></p></div></section>
<section id="stream" hidden><h1>What if the clock pays to learn?</h1><p>32 independent learners start with empty tables. Each starts new adviser opinions for each history and keeps the value estimates. After block four, inspection accuracy drops from 95% to 70% without warning.</p>
<div class="board"><h2>Extra cost per history against two surprises</h2><div class="scroll" id="blocks"></div><p>Lower is better. Teal indicates a saving. Every block contains 32 new histories per learner. Paid probes count toward cost.</p></div>
<div class="board"><h2>Where the evidence comes from</h2><p>In the online experiment, one in eight visits on average gets a random invitation to inspect or skip. Only these randomized comparisons update check value. The rolling version keeps at most 128 probe outcomes per cell.</p><p>The fixed table had 277,821 training purchases before this test. Its deployment cost excludes training. The online learners pay as they go. Comparing those costs requires knowing how long the table will be used.</p></div></section>
<footer>Local observational replay · <a href="README.md">Research notes</a> &nbsp;·&nbsp; <a href="trial/paired.csv">Clock trace</a> &nbsp;·&nbsp; <a href="results.csv">All comparisons</a></footer></main>
<script>
const data=/*data*/, $=id=>document.getElementById(id),f=n=>n.toLocaleString('en-US',{maximumFractionDigits:3}),plus=n=>(n>0?'+':'')+n.toFixed(3)
let timer
const go=t=>{$('slide').value=t;paint()}
function stop(){clearInterval(timer);timer=0;$('play').textContent='▶ Play'}
function dial(x){
 const point=v=>[106+85*Math.sin(v*2.1),108-85*Math.cos(v*2.1)].join(' ')
 let ticks=''
 for(let i=-10;i<=10;i++)ticks+='<path d="M106 23v'+(i%5?5:10)+'" transform="rotate('+(i*2.1*18/Math.PI)+' 106 108)" stroke="#809bb3" stroke-width="1.2"/>'
 return '<svg viewBox="0 0 212 177" role="img" aria-label="Inner score '+plus(x)+'"><path d="M'+point(-1)+'A85 85 0 1 1 '+point(1)+'" fill="none" stroke="#294257" stroke-width="7"/>'+ticks+'<path d="M106 23 A85 85 0 0 '+ +(x>=0)+' '+point(x)+'" fill="none" stroke="var(--t)" stroke-width="5" stroke-linecap="round"/><path d="M106 108L'+point(x)+'" stroke="var(--t)" stroke-width="2.6"/><circle cx="106" cy="108" r="6" fill="var(--t)"/><g text-anchor="middle"><text x="106" y="10">0</text><text x="33" y="170">−1</text><text x="179" y="170">+1</text><text class="digit" x="106" y="144">'+plus(x)+'</text><text x="106" y="164">Inner</text></g></svg>'
}
function panel(id,world,t){
 const rows=data.live.filter(v=>v.world===world),r=rows.find(v=>v.t===t)
 const title={brief:'Restored after four',lasting:'Lasting reversal',outage:'Both roads blocked'}[world]
 const state=r.j0===4?(r.heard?'Reversed':'Restored'):r.j1?'Original held':r.j0===1?'Cancelled':r.n1?'Surprise '+r.n1:'Updating'
 const action=(r.route===r.advice?'Follow A':'Oppose A')
 let html='<div class="row"><h2>'+title+'</h2><b>'+state+'</b></div><div class="gauge">'+dial(r.x1)+'<section><small>Outer choice</small><strong>'+action+'</strong><small>'+(r.check?'Paid check':r.j0>1?'Trial vote':'Default')+'</small><strong>'+(r.y?'On time':'Late')+'</strong><div class="muted">Evidence '+(r.b===1?'+1':'−1')+'</div></section></div>'
 html+='<div class="tape">'+rows.map(v=>'<button class="'+(v.y?'y':'n')+'" aria-current="'+(v.t===t)+'" aria-label="Visit '+v.t+(v.y?' on time':' late')+'" data-visit="'+v.t+'">'+v.t+'<span>'+(v.y?'✓':'×')+'</span></button>').join('')+'</div>'
 html+='<div class="row footline"><span>Word '+r.word+' &nbsp;·&nbsp; Reply '+r.heard+'</span><span>'+(r.j0===4?'Decision bit':'Evidence bit')+'</span></div>'
 $(id).innerHTML=html
}
function paint(){
 const t=Number($('slide').value),w=$('world').value
 $('visit').textContent='Visit '+t
 panel('lasting','lasting',t);panel('branch',w,t)
 let note=t<23?['Same starting opinion','Both inner clocks strongly favour A. The visitor sees the recommendation and one road’s outcome.']:
 t<26?['One history, two possible futures','The opposing evidence is identical. A successful trip against A can count against the adviser just as a failed trip with A can.']:
 t===26?['Four contradictions. The old opinion is parked.','The fourth update would leave a small positive score. The new rule inverts those four updates to reconstruct the earlier +0.954. The next visit requires a check.']:
 w==='outage'?['When both roads fail','On the first checked visit the blocked road returns a late result while opposing A. That supports the old sign and cancels the trial in this trace. Only the grader knows both roads were blocked.']:
 t===27?['Same check. Same success. Different meaning.','Both receivers followed a paid cue against A. With a lasting reversal only the chosen road worked. After restoration either road worked. The next three visits test the opposite opinion without further checks.']:
 t<30?['Acting against the stored opinion','Both inner scores remain at +0.954. The outer votes are separating. The adviser is now reliable again on the right.']:
 ['One clock reverses. The other restores.','At visit 30 the last return bit carries the verdict. Four votes support reversal on the left. Only one supports it on the right. Later visits resume ordinary updates.']
 $('caption').innerHTML='<b>'+note[0]+'</b><p>'+note[1]+'</p>'
}
for(const [id,value] of [['prev',-1],['next',1],['check',27],['end',30]])$(id).onclick=()=>{stop();go(value<2?+$('slide').value+value:value)}
$('play').onclick=()=>{if(timer)return stop();if(+$('slide').value===34)go(22);$('play').textContent='Ⅱ Pause';timer=setInterval(()=>{go(+$('slide').value+1);if(+$('slide').value===34)stop()},1250)}
$('world').onchange=$('slide').oninput=()=>{stop();paint()}
document.onclick=e=>{let b=e.target.closest('button[data-visit]');if(b){const id=b.closest('article').id;stop();go(+b.dataset.visit);b=document.querySelector('#'+id+' [aria-current=true]');b?.focus({preventScroll:true})}}
function table(header,rows){
 return '<table><thead><tr>'+header.map(k=>'<th>'+k+'</th>').join('')+'</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map(k=>'<td'+(Array.isArray(k)?' class="'+k[1]+'">'+k[0]:'>'+k)+'</td>').join('')+'</tr>').join('')+'</tbody></table>'
}
function showAngles(grid,price,high){
 const pi=Math.PI,rad=[0,.2,.32,.60,.80,1],p=t=>[95+76*Math.cos(t),95-76*Math.sin(t)].join(' ')
 const point=(x,n)=>{let v=Math.acos(x*Math.sqrt(3)/2)/2;return [v,pi-v,pi+v,2*pi-v][n]}
 const bounds=[]
 for(let n=0;n<4;n++){
   const chosen=grid.slice(Math.min(2,n)*5,Math.min(2,n)*5+5).filter(g=>g>price).length
   if(chosen)bounds.push([point(rad[chosen],n),point(-rad[chosen],n)].sort((a,b)=>a-b))
 }
 let ring='<svg viewBox="0 0 190 190" aria-label="Signed angular check intervals" role="img"><circle cx="95" cy="95" r="76" stroke="#324658" fill="none" stroke-width="9"/><path d="M7 95H183 M95 7V183" stroke="#516678"/>'
 for(const [a,b] of bounds)ring+='<path d="M'+p(a)+' A76 76 0 0 0 '+p(b)+'" fill="none" stroke="var(--teal)" stroke-width="10"/>'
 for(let i=0;i<4;i++)ring+='<text x="'+(95+[1,-1,-1,1][i]*32)+'" y="'+(99+[-1,-1,1,1][i]*32)+'" text-anchor="middle">n='+i+'</text>'
 const arcs=bounds.map(pair=>pair.map(t=>(t*180/pi).toFixed(2)+'°').join(' – ')).join(' &nbsp; / &nbsp; ')
 $('sectors').innerHTML=ring+'</svg><div><h2>Check regions on the inner clock</h2><b>'+(arcs||'No paid checks')+'</b><p>Read counterclockwise from the right. Each quadrant holds a separate surprise count. '+(high&&price===.1?'The three intervals reproduced every decision in the 24,576-visit six-triad replay.':'These intervals show the projected policy. The six-triad validation used 95% accuracy and price 0.10.')+'</p></div>'
}
function report(){
 const acc=$('accuracy').value,free=$('budget').value==='free',fork=$('fork').value
 $('price').disabled=acc!=='0.95'||!free
 if($('price').disabled)$('price').value='0.1'
 const cost=+$('price').value,high=acc==='0.95'
 $('trainingTitle').textContent='Learned check value · '+(high?'95':'70')+'% training accuracy'
 const grid=data.gain[high?'high':'low']
 $('matrix').innerHTML=table(['Surprises','0–.20','>.20–.32','>.32–.60','>.60–.80','>.80–1'],['None','One','Two or three'].map((q,i)=>[q,...grid.slice(5*i,5*i+5).map(z=>z===null?'—':[(z*100).toFixed(1),z>cost?'hot':''])]))
 showAngles(grid,cost,high)
 const names={one:'One surprise',two:'Two surprises',flip:'Automatic reversal',trial:'Reversible trial',learned:high?'Learned checks':'95% table reused',combined:'95% table + trial',local:'70% table',sensor:'Two + context',habit:'No checks',frozen:'Frozen after 32',uncertain:'Uncertainty only'}
 const prefix='challenge_'+[acc,$('budget').value,cost,''].join('_')
 const records=data.tests.filter(r=>r.fork===fork&&r.condition.startsWith(prefix)&&names[r.condition.slice(prefix.length)]).sort((a,b)=>a.penalty-b.penalty)
 $('summary').innerHTML=table(['Policy','Checks','Denied','Errors','Next 12','Cost'],records.map((r,i)=>[names[r.condition.slice(prefix.length)],f(r.paid),f(r.refused),f(r.errors),f(r.next12),[f(r.penalty),i?'':'hot']]))
 $('testNote').textContent='Cost includes avoidable errors, checks at '+cost.toFixed(3)+' and any context reads at 0.01. Next 12 counts A errors just after the four challenge visits, or the corresponding steady period. '+(cost!==.1?'Only the five price-sensitivity policies were run. ':'')+'Price options beyond 0.10 require unrestricted 95% inspections.'
}
for(const id of ['fork','accuracy','budget','price'])$(id).onchange=report
function streams(){
 const names={online:'Learn as you go',rolling:'Recent probe history',randomCost:'Two + same probes',highFixed:'Fixed 95% table',lowFixed:'Fixed 70% table',permuted:'Random cell control'}
 $('blocks').innerHTML=table(['Policy',1,2,3,4,5,6,7,8],Object.entries(names).map(([p,title])=>[title,...data.online.filter(r=>r.policy===p).map(r=>[r.lossPerHistoryVsTwo.toFixed(2),r.lossPerHistoryVsTwo<0?'hot':'warm'])]))
}
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>{stop();document.querySelectorAll('nav button').forEach(k=>{k.setAttribute('aria-pressed',String(k===b));$(k.dataset.page).hidden=k!==b})})
paint();report();streams()
</script></body></html>
