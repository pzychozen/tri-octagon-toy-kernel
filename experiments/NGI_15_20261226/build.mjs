// Build a single offline viewer from the study's recorded aggregates.
// Run "node build.mjs" to regenerate or "node build.mjs --check" to compare.
import {readFileSync, writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'

function table(name){
  const csv=readFileSync(new URL('prediction/'+name+'.csv',import.meta.url),'utf8')
  const [header,...lines]=csv.trim().split(/\r?\n/)
  const keys=header.split(',')
  return lines.map(line=>{
    const cells=line.split(',')
    assert.equal(cells.length,keys.length)
    return Object.fromEntries(cells.map((v,i)=>[keys[i],v!==''&&Number.isFinite(+v)?+v:v]))
  })
}
const data={phases:table('phases').filter(r=>r.relative!=='all'),recovery:table('recovery'),
  scores:table('outcomes').filter(r=>['repeat','alternate','switch','iid','return'].includes(r.name))}
for(const r of data.phases)assert(r.N===192&&r.follow+r.reverse+r.abstain===r.N)
for(const r of data.recovery)assert(r.N===192&&r.allThree<=Math.min(r.follow,r.pause,r.reverse))
for(const r of data.scores)assert(r.low<=r.diffPP&&r.diffPP<=r.high&&r.histories===192)
for(const policy of data.recovery){
  for(const [name,part] of [['switch','alternate'],['return','iid'],['return','alternate']]){
    const points=data.phases.filter(r=>r.name===name&&r.part===part&&r.kind===policy.kind)
    assert.deepEqual(points.map(r=>r.relative),Array.from({length:10},(_,i)=>i))
  }
}

// This function and the numeric records are embedded directly in the page.
function viewer({phases,recovery,scores}){
  const el=id=>document.getElementById(id)
  const labels={trit:'NGI 15 · Tendency',doubt:'NGI 16 · Doubt',strict:'Doubt at 0.50',
    address:'Request counts + tendency',addressDoubt:'Request counts + doubt',
    favorite:'Shared favorite',one:'First lesson only',uniform:'Uniform motion',follow:'Always follow',
    reverse:'Always reverse',noAlarm:'Confidence only',rate:'Decaying hit rates',cue:'Current lesson supplied',
    scalarTrit:'Scalar tendency',scalarDoubt:'Scalar doubt'}
  const options=(node,keys,selected)=>{for(const k of keys)node.add(new Option(labels[k],k,false,k===selected))}
  options(el('policy'),recovery.map(r=>r.kind),'doubt')
  const transitions=[
    ['switch','alternate','The rule changes on a hidden turn between 17 and 25. A pattern that repeated 90% of the time now reverses every turn.'],
    ['return','iid','On turn 33 the next lesson becomes a fair independent draw. Pausing keeps the shared favorite active.'],
    ['return','alternate','On turn 65 the random sequence starts alternating. Reversing the previous observation can now help.']
  ]
  const colors=['var(--mint)','var(--gold)','var(--blue)']
  const pct=n=>n.toFixed(3)+'%'
  const signed=n=>(n>0?'+':'')+n.toFixed(3).replace('-','−')
  let current,turn=9
  function read(){
    const r=current[turn],values=[r.follow,r.abstain,r.reverse]
    const focus=+(el('phase').querySelector(':checked').value)==1?1:2
    el('counts').innerHTML=values.map((n,j)=>'<span style="--c:'+colors[j]+'"><i></i>'+['Follow','Pause','Reverse'][j]+'<b>'+n+'</b></span>').join('')
    el('selected').textContent='Changed turn '+(turn+1)
    el('choice').textContent=values[focus]
    el('action').textContent=focus===1?'paused':'reversed'
    el('correct').textContent=r.right+' chose the correct lesson. '+pct(r.pct)+' of the '+(30*r.N).toLocaleString('en-US')+' signs were decoded correctly.'
    el('announce').textContent=labels[r.kind]+', turn '+(turn+1)+'. Follow '+r.follow+', pause '+r.abstain+', reverse '+r.reverse+'.'
    const ticks=[]
    for(let k=0;k<r.N;k++){
      const color=k<r.follow?colors[0]:k<r.follow+r.abstain?colors[1]:colors[2]
      ticks.push('<path transform="rotate('+(360*k/r.N)+')" d="M0 -96 V-'+(k%16?82:76)+'" stroke="'+color+'" stroke-width="1.65"/>')
    }
    el('ticks').innerHTML=ticks.join('')
    el('choice').style.color=colors[focus]
  }
  function render(){
    const [name,part,text]=transitions[+el('phase').querySelector(':checked').value]
    const kind=el('policy').value
    current=phases.filter(r=>r.name===name&&r.part===part&&r.kind===kind)
    el('narrative').textContent=text
    el('bars').innerHTML=current.map((r,j)=>{
      const desc='Turn '+(j+1)+', '+r.follow+' follow, '+r.abstain+' pause, '+r.reverse+' reverse'
      const bars=[r.follow,r.abstain,r.reverse].map((n,k)=>'<span style="height:'+(n*100/r.N)+'%;background:'+colors[k]+'"></span>').join('')
      return '<label title="'+desc+'"><input type="radio" name="turn" aria-label="'+desc+'" value="'+j+'" '+(j===turn?'checked':'')+'><span class="stack">'+bars+'</span><b>'+(j+1)+'</b></label>'
    }).join('')
    el('breakdown').innerHTML=current.map((r,i)=>'<tr><th scope="row">'+(i+1)+'</th><td>'+r.follow+'</td><td>'+r.abstain+'</td><td>'+r.reverse+'</td><td>'+r.right+'</td><td>'+pct(r.pct)+'</td></tr>').join('')
    el('comparison').value=name
    compare()
    read()
  }
  function compare(){
    const sample=scores.filter(r=>r.name===el('comparison').value)
    const extent=Math.ceil(Math.max(...sample.flatMap(r=>[Math.abs(r.low),Math.abs(r.high)]))*2)/2
    const x=v=>50+v*50/extent
    el('extent').textContent='−'+extent+' to +'+extent+' pp'
    el('sample').textContent=sample[0].n.toLocaleString('en-US')+' signs per policy · 192 paired histories'
    el('scoreRows').innerHTML=['favorite','trit','doubt','strict','address','addressDoubt','cue','one','uniform','follow','reverse','rate','noAlarm','scalarTrit','scalarDoubt'].map(key=>{
      const r=sample.find(z=>z.kind===key)
      const color=r.low>0?'var(--mint)':r.high<0?'var(--rose)':'var(--blue)'
      const interval='<div class="rail" aria-hidden="true"><span style="left:'+x(r.low)+'%;width:'+(x(r.high)-x(r.low))+'%"></span><i style="left:'+x(r.diffPP)+'%"></i></div>'
      return '<tr style="--c:'+color+'"><th scope="row">'+labels[key]+'</th><td>'+pct(r.pct)+'</td><td class="visual">'+interval+'</td><td style="color:var(--c)">'+signed(r.diffPP)+'</td><td>['+signed(r.low)+', '+signed(r.high)+']</td></tr>'
    }).join('')
  }
  el('stages').innerHTML=recovery.map(r=>'<tr><th scope="row">'+labels[r.kind]+'</th><td>'+r.follow+'</td><td>'+r.pause+'</td><td>'+r.reverse+'</td><td class="total">'+r.allThree+'</td></tr>').join('')
  el('phase').onchange=render
  el('policy').onchange=render
  el('bars').onchange=e=>{turn=+e.target.value;read()}
  el('comparison').onchange=compare
  render()
}

const html=String.raw`<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>When the rhythm changes · NGI 15 and 16</title>
<style>
:root{color-scheme:dark;--bg:#0a111b;--card:#101c29;--ink:#edf3ff;--quiet:#b1c2d6;--line:#2a3b50;--mint:#5be2c4;--blue:#91abff;--gold:#ffbc71;--rose:#ffa3b5;--mono:ui-monospace,Consolas,monospace}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 system-ui,sans-serif;font-variant-numeric:tabular-nums}
main,header{width:min(1120px,94%);margin:auto}
header,.row,.tabs,.legend,.controls{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
header,.row,.controls{justify-content:space-between}
header{border-bottom:1px solid var(--line);padding:16px 0}
.brand{display:flex;gap:11px;align-items:center;font-weight:680}
small,.eyebrow,.eyetext{font:600 12px/1.5 var(--mono);color:var(--mint);letter-spacing:.08em;text-transform:uppercase}
small,.eyetext,.caption,p,footer{color:var(--quiet)}
h1,h2,h3,p{margin:0}
h1{font-size:clamp(32px,4.4vw,52px);line-height:1.14;letter-spacing:-.045em;margin:29px 0 8px}
h2{font-size:24px;letter-spacing:-.03em}
h3{font-size:19px}
.lead{max-width:850px;font-size:17px}
section{margin-top:23px;border:1px solid var(--line);border-radius:14px;background:var(--card);overflow:hidden}
.pad,.controls{padding:20px 24px}
.controls{border-bottom:1px solid var(--line)}
fieldset{border:0;margin:0;padding:0;min-width:0}
.tabs{background:var(--bg);border-radius:8px;padding:4px;gap:2px}
.tabs label,#bars label{position:relative;cursor:pointer}
.tabs span,select{display:block;color:var(--quiet);padding:9px 12px;font:600 14px/1.3 system-ui,sans-serif;border-radius:6px}
.tabs input,#bars input{position:absolute;inset:0;width:100%;height:100%;opacity:0;cursor:pointer;margin:0}
.tabs input:checked+span{background:#29415a;color:#fff}
.tabs label:hover span{color:#fff}
select{background:#0b1521;color:var(--ink);border:1px solid #526781;max-width:100%}
:focus-visible,input:focus-visible+span{outline:3px solid var(--gold);outline-offset:3px}
select:focus-visible,summary:focus-visible{outline:3px solid var(--gold)}
.grid{display:grid;grid-template-columns:minmax(0,1fr) 290px}
.grid aside{border-left:1px solid var(--line);display:flex;flex-direction:column;align-items:center;justify-content:center;text-align:center;background:#0e1824}
.dial{position:relative;display:grid;place-items:center;width:min(208px,100%);aspect-ratio:1;margin:7px 0 13px}
.dial svg{position:absolute;width:100%;height:100%;inset:0}
.dial strong{font:600 40px/1.1 var(--mono);display:block}
.dial div{font:14px/1.65 system-ui;color:var(--quiet)}
#narrative{min-height:45px;margin:6px 0 12px}
.caption,#correct{font-size:14px}
.legend{gap:20px;margin:12px 0}
.legend span{display:flex;align-items:center;gap:7px;font-size:14px;color:var(--quiet)}
.legend i{height:9px;width:9px;border-radius:2px;background:var(--c)}
.legend b{color:var(--c);font-family:var(--mono)}
.plot{display:grid;grid-template-columns:36px 1fr;margin:20px 0 5px}
.axis{height:194px;display:flex;flex-direction:column;justify-content:space-between;color:var(--quiet);font:12px var(--mono)}
#bars{display:grid;grid-template-columns:repeat(10,1fr);gap:clamp(4px,1.3vw,16px);position:relative}
#bars label{text-align:center;min-width:0}
.stack{display:flex;flex-direction:column-reverse;height:194px;border-radius:4px;overflow:hidden;opacity:.78}
#bars input:checked+.stack,#bars label:hover .stack{opacity:1;box-shadow:0 0 0 2px var(--card),0 0 0 3px #f0f6ff}
#bars b{display:block;color:var(--quiet);font:14px var(--mono);padding:9px 0 2px}
#bars input:checked~b{color:#fff;font-weight:bold}
.sr{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}
details{padding:12px 24px 16px;border-top:1px solid var(--line)}
summary{cursor:pointer;color:var(--mint);font-size:14px;font-weight:600}
details p,.pad>p{margin-top:8px}
table{border-collapse:collapse;width:100%;text-align:right;font:14px var(--mono);margin-top:14px}
th,td{border-top:1px solid var(--line);padding:11px 8px;white-space:nowrap}
th{font:550 14px system-ui}th:first-child{text-align:left;padding-left:0}
thead th{color:var(--quiet);font-size:13px}
tbody tr:hover{background:#192a3c}
.total{color:var(--mint);font-weight:700}
.visual{width:33%;text-align:center}
.rail{position:relative;height:16px;background:linear-gradient(90deg,transparent calc(50% - .5px),#748ca8 calc(50% - .5px),#748ca8 calc(50% + .5px),transparent calc(50% + .5px))}
.rail span,.rail i{position:absolute;background:var(--c);top:7px;height:2px}
.rail i{width:8px;height:8px;top:4px;border-radius:50%;margin-left:-4px}
footer{font-size:14px;padding:22px 2px 45px}
@media(max-width:840px){.grid{grid-template-columns:1fr}.grid aside{border:0;border-top:1px solid var(--line);display:grid;grid-template-columns:150px 1fr;gap:8px}.dial{grid-row:1/3;margin:0}.dial strong{font-size:30px}.visual{display:none}}
@media(max-width:610px){.pad,.controls,details{padding:15px}.tabs{display:grid;width:100%;grid-template-columns:repeat(3,1fr)}.tabs span{text-align:center;font-size:13px;padding:8px 3px}header small{display:none}.legend{gap:10px}.legend span{font-size:13px;gap:4px}.grid aside{grid-template-columns:118px 1fr}.dial strong{font-size:23px}.dial div{font-size:12px}th,td{padding:9px 3px;white-space:normal;font-size:12px}table,.caption{font-size:13px}td:last-child{overflow-wrap:anywhere}#correct{font-size:13px}.axis{font-size:11px}}
</style>
</head>
<body>
<header>
<div class="brand"><svg width="34" height="34" viewBox="-18 -18 36 36" fill="none" stroke-width="1.6" aria-hidden="true"><circle r="15.5" stroke="#52718e"/><path d="M0-15.5 13.4 7.75H-13.4Z" stroke="#5be2c4"/><path d="M0 12 10.4-6H-10.4Z" stroke="#91abff"/><circle r="2" fill="#ffbc71"/></svg>NGI 15 + 16 <span class="eyetext">/ Rhythm</span></div>
<small>Seven triads · 192 preparations · Offline replay</small>
</header>
<main>
<h1>When the rhythm changes</h1>
<p class="lead">The clock has learned two lessons, each avoiding a different opening. Can it hear which one to use through the spring, and tell when to pause? Watch how 192 receivers respond to a hidden change.</p>
<section aria-label="Response over ten turns">
<div class="controls">
<fieldset><legend class="sr">Select a transition</legend><div id="phase" class="tabs">
<label><input type="radio" name="phase" value="0"><span>Abrupt switch</span></label>
<label><input type="radio" name="phase" value="1"><span>Pattern lost</span></label>
<label><input type="radio" name="phase" value="2" checked><span>Pattern returns</span></label>
</div></fieldset>
<label><span class="sr">Receiver policy</span><select id="policy"></select></label>
</div>
<div class="grid">
<div class="pad">
<h2>First ten turns after the change</h2>
<p id="narrative" class="caption"></p>
<div class="legend" id="counts"></div>
<div class="plot">
<div class="axis" aria-hidden="true"><span>192</span><span>144</span><span>96</span><span>48</span><span>0</span></div>
<div id="bars" role="radiogroup" aria-label="Turn after change"></div>
</div>
<p class="caption">Select a bar or use the arrow keys. Each bar counts all 192 receivers.</p>
</div>
<aside class="pad">
<div class="eyebrow" id="selected"></div>
<div class="dial" aria-hidden="true"><svg viewBox="-100 -100 200 200"><circle r="68" fill="none" stroke="#304354"/><g id="ticks"></g></svg><div><strong id="choice"></strong>of 192 <span id="action"></span></div></div>
<p class="caption" id="correct"></p><span class="sr" id="announce" role="status"></span>
</aside>
</div>
<details><summary>Read the turn counts and scoring</summary>
<p>Follow uses the previous vote. Reverse uses the other lesson. Pause favors the shared opening and keeps listening. The ring groups one tick per receiver by choice. Correct counts only receivers selecting the current lesson. Each decodes 30 signed messages, including during a pause.</p>
<table aria-label="Counts for individual turns"><thead><tr><th>Turn</th><th>Follow</th><th>Pause</th><th>Reverse</th><th>Correct</th><th>Signs</th></tr></thead><tbody id="breakdown"></tbody></table>
</details>
</section>

<section class="pad">
<div class="eyebrow">Recovery · 96 turns</div>
<h2>Did the same clock follow, pause and reverse?</h2>
<p>The stream repeats 90% of the time, becomes random, then alternates. Each stage lasts 32 turns. The last column counts receivers meeting all three conditions, with at least five of the final eight choices in each stage matching the indicated behavior.</p>
<table aria-label="Same receiver recovery counts"><thead><tr><th>Policy</th><th>Follow</th><th>Pause</th><th>Reverse</th><th>All three</th></tr></thead><tbody id="stages"></tbody></table>
<p class="caption">This descriptive criterion was chosen after examining the results. Request-count controls can see all previous requests. The two geometric policies use local spring measurements alone.</p>
</section>

<section>
<div class="pad">
<div class="row"><div><div class="eyebrow">Full run · Sign accuracy</div><h2>Was prediction worth it?</h2></div>
<label><span class="sr">Comparison environment</span><select id="comparison"><option value="return">Three stages · 96 turns</option><option value="switch">Abrupt switch · 40 turns</option><option value="repeat">90% repeat · 40 turns</option><option value="alternate">Alternate · 40 turns</option><option value="iid">Random · 40 turns</option></select></label>
</div>
<p class="caption" id="sample"></p>
<p>Gain measures the change in percentage points (pp) against always using the shared favorite. A positive gain means more correct signs. The center line marks zero.</p>
<table aria-label="Sign accuracy and paired differences from shared favorite">
<thead><tr><th>Policy</th><th>Accuracy</th><th id="extent" class="visual"></th><th>Gain</th><th>95% interval</th></tr></thead><tbody id="scoreRows"></tbody>
</table>
<p class="caption">Each interval uses the mean paired difference ± 1.96 standard errors across histories. Comparisons are exploratory. Selecting a transition above resets this table to the corresponding full experiment.</p>
</div>
<details><summary>What each policy sees</summary>
<p>NGI 15 increments or decrements a three-level tendency after successive definite votes. NGI 16 puts a confidence estimate and a surprise count inside the last vote's angular sector. It pauses at confidence magnitude ≤ 0.32 or after two surprises, then keeps updating from contact. A tied vote also pauses both policies. The stricter scalar variant uses 0.50.</p>
<p>The spring compares measured hits per available packet. Request counts use a complete histogram after each turn. Only the supplied-lesson control sees the current lesson before commitment. The scalar controls matched all recorded geometric decisions in these five tests.</p>
<p>Geometric doubt uses finer angular precision on the same seven triads. In random traffic it still loses to the shared favorite. Abrupt switches reveal another cost as confidence takes time to reverse. The study uses simulated messages and programmed read and write rules.</p>
</details>
</section>
<footer>Isolated NGI investigation · Recorded aggregates from outcomes.csv, phases.csv and recovery.csv. The viewer reads no live kernel state. Rebuild locally with <code>node build.mjs</code>.</footer>
</main>
<noscript>Enable JavaScript to inspect the embedded measurements.</noscript>
<script>
(${viewer.toString()})(${JSON.stringify(data).replaceAll('<','\\u003c')})
</script>
</body>
</html>
`
const path=new URL('Rhythm.html',import.meta.url)
if(process.argv.includes('--check'))assert(readFileSync(path,'utf8').replaceAll('\r','')===html,'Viewer differs from measurements')
else writeFileSync(path,html)
console.log('Rhythm.html',data.phases.length,'turn summaries and',data.scores.length,'policy scores')
