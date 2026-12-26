<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>NGI 11 · Who checks the inspector?</title>
<style>
:root{--ink:#edf4fc;--dim:#a1b5c7;--rule:#293c50;--well:#101f2e;--a:#64e2c9;--b:#ffbb7e;--c:#a99ffb}
*{box-sizing:border-box}body{margin:0;background:#09131e;color:var(--ink);font:15px/1.48 "Segoe UI",system-ui,sans-serif}
main{width:min(1120px,94%);margin:auto;padding:22px 0 36px}h1{font-size:clamp(29px,4vw,40px);line-height:1.08;letter-spacing:-.037em;margin:21px 0 8px}h2{font-size:21px;margin:0;letter-spacing:-.022em}p{margin:7px 0;color:var(--dim)}strong{color:var(--ink)}header,nav,.bar,.row,.keys,footer{display:flex;align-items:center;gap:11px;flex-wrap:wrap}
header,.row{justify-content:space-between}header{border-bottom:1px solid var(--rule);padding-bottom:16px}header b,small,th,.tag,svg text{font:600 12px/1.5 Consolas,monospace;text-transform:uppercase;letter-spacing:.07em}header b{color:var(--a);font-size:15px}header span{margin-left:13px}header span,small,footer,th{color:var(--dim)}button,select{font:inherit;font-size:14px;cursor:pointer;border:1px solid #344c62;background:#16283a;color:var(--ink);border-radius:7px;padding:8px 13px}button:hover,select:hover{border-color:var(--a)}nav{gap:6px}button[aria-pressed=true]{background:var(--a);border-color:var(--a);color:#092021;font-weight:700}.bar{margin:18px 0}label{display:flex;align-items:center;gap:8px;color:var(--dim);font-size:14px}select{max-width:100%}.grid{display:grid;grid-template-columns:1.06fr .94fr;gap:14px}article,.note,.tray{border:1px solid var(--rule);border-radius:13px;background:var(--well);padding:19px;min-width:0}article svg{display:block;width:100%}.tag{color:var(--a)}.note{border-left:3px solid var(--a);margin-top:14px;padding:13px 18px}.note p{margin:3px 0}footer{margin-top:16px;font-size:13px}a{color:var(--a);text-decoration:none}a:hover{text-decoration:underline}.value{font-size:28px;font-weight:600;letter-spacing:-.035em}.number,td,output,.value{font-variant-numeric:tabular-nums}.keys{font-size:13px;color:var(--dim);margin:10px 0 0;justify-content:center}.dot{background:currentColor;display:inline-block;width:9px;height:9px;border-radius:100%;margin-right:6px}.mint{color:var(--a)}.apricot{color:var(--b)}.lilac{color:var(--c)}
svg text{fill:var(--dim)}svg .hero{font:600 22px 'Segoe UI',sans-serif;letter-spacing:-.02em;fill:var(--ink);text-transform:none}svg .big{font-size:15px}
#dial{max-width:435px;margin:auto}.track{height:9px;background:#24384a;border-radius:10px;position:relative;margin:16px 0 4px}.track:before{content:"";position:absolute;top:-4px;height:17px;width:1px;background:#c3d4db;left:50%}.segment{position:absolute;height:100%;border-radius:8px;background:currentColor}.stat{padding:13px 0;border-bottom:1px solid var(--rule)}.stat:last-child{border-bottom:0}.stat b{font-size:18px}.tray{margin-top:14px}.scroll{overflow-x:auto}
table{width:100%;border-collapse:collapse;text-align:right;white-space:nowrap}th,td{padding:10px;border-bottom:1px solid var(--rule)}th:first-child,td:first-child{text-align:left}input{accent-color:var(--a);min-width:70px;flex:1}.bar output{min-width:77px}.split{display:grid;grid-template-columns:1fr 1fr;gap:12px}.money{font:600 32px Consolas,monospace;margin:10px 0 4px}.meter{margin:6px 0 14px;background:#263b4d;border-radius:3px;height:10px}.meter i{background:currentColor;display:block;height:100%;border-radius:3px}.call{margin-top:12px;padding:11px;border-radius:7px;background:#182c3d}.tiny{font-size:13px}
@media(max-width:840px){.grid{grid-template-columns:1fr}main{padding-top:16px}button,select{padding:7px 9px}article,.tray{padding:14px}.bar{gap:8px}header{gap:13px}nav{gap:5px}header span{margin-left:10px}h2{font-size:19px}#dial{max-width:360px}#wave svg{min-width:440px}.bar label{flex-wrap:wrap}}
</style></head><body><main>
<header><div><b>◈ &nbsp;NGI 11</b><span>Tri-Octagon · Decision studies</span></div>
<nav aria-label="Experiments"><button data-tab="regions" aria-pressed="true">Moving regions</button><button data-tab="motion">Shared changes</button><button data-tab="transfer">A teaches B</button><button data-tab="price">Check value</button></nav></header>
<section id="regions"><h1>Who checks the inspector?</h1><p>Three check regions start at zero width. Each learns from the outcome of buying or skipping an inspection near its edges.</p>
<div class="bar"><label>Test<select id="kind"><option value="street">Ordinary route histories</option><option value="fixture">Asymmetric benchmark</option></select></label><button id="back" aria-label="Previous stage">←</button><input aria-label="Training stage" id="stage" type="range" min="0" max="3" value="1"><button id="forward" aria-label="Next stage">→</button><output id="stageText"></output></div>
<div class="grid"><article><div class="row"><small>Registered opinion angle</small><span class="tag" id="quality"></span></div><div id="dial"></div><div class="keys"><span class="mint"><i class="dot"></i>0 surprises</span><span class="apricot"><i class="dot"></i>2 surprises</span><span class="lilac"><i class="dot"></i>3 surprises</span></div></article>
<article><h2 id="regionTitle"></h2><p>Each bar enlarges the local region around its starting center. The thin mark stays fixed as the boundaries move.</p><div id="bars"></div><p class="tiny">Local range ±15°. Width and center shifts are averages over 32 streams. The one-surprise quadrant was excluded by design.</p></article></div>
<div class="note" id="shapeNote"></div></section>
<section id="motion" hidden><h1>Do the two angles move together?</h1><p>Compare the observed reliability angles of A and B over 32 windows. The detector receives no inspector labels.</p>
<div class="bar"><label>Situation<select id="world"></select></label><label>Paired history<select id="history"></select></label><label>Checks in summary<select id="size"><option>16</option><option>48</option><option selected>128</option></select></label></div>
<div class="grid"><article><div class="row"><h2>Observed angles</h2><small id="waveTag"></small></div><div id="wave" class="scroll"></div><div class="keys"><span class="mint"><i class="dot"></i>Adviser A</span><span class="apricot"><i class="dot"></i>Adviser B</span><span>Gaps indicate insufficient evidence</span></div></article><article id="verdict"></article></div>
<div class="note" id="motionNote"></div><div class="tray"><h2>How many checks does the moving clock need?</h2><p>Separate test with two continuous angles and the NGI 10 invitation rule. Each row has 256 shared and 256 independent preparations.</p><div class="scroll" id="cheap"></div></div></section>
<section id="transfer" hidden><h1>Can A change what B does next?</h1><p>Replay the seven-triad test. B keeps the same opinion while only A receives new outcomes. This test assumes a common inspector.</p>
<div class="bar"><label>Match<select id="pair"></select></label><span class="tag" id="prior"></span></div><div class="grid"><article id="strong"></article><article id="weak"></article></div>
<div class="note" id="pairNote"></div><div class="tray"><h2>Same spending, different assignments</h2><p>Separate simulation with 16,384 first decisions for B and 9,684 inspections. Shuffling reassigns the same purchases between paired histories.</p><div class="scroll" id="shuffle"></div></div></section>
<section id="price" hidden><h1>Was it worth asking?</h1><p>These two worlds have identical paid records. Randomly withholding 10% of planned checks reveals what happens when the default is used instead.</p>
<div class="bar"><label for="cost">Price of one inspection</label><input id="cost" type="range" min="0" max="0.30" step=".01" value=".10"><output id="costText"></output></div><div class="grid"><article id="worldA"></article><article id="worldB"></article></div><div class="note"><b>The inspector has 90% accuracy in both worlds.</b><p>World A has many more visits when both roads work. The same advice has a different value because the default works more often. The slider reprices the measured arrival rates without rerunning the experiment.</p></div></section>
<footer>Local observational replay · <a href="README.md">Research notes</a> · <a href="Doubt_corrected.html">Corrected NGI 10 replay</a> · <a href="methods.md">Methods</a></footer>
</main><script>
const data=/*evidence*/, $=id=>document.getElementById(id),f=(x,n=2)=>x.toFixed(n),fmt=x=>x.toLocaleString('en-US'),sg=(v,n=2)=>(v>0?'+':'')+f(v,n),pct=n=>f(100*n,1)+'%'
const colors=['#64e2c9','#ffbb7e','#a99ffb'],style=['mint','apricot','lilac']
const table=(head,rows)=>'<table><thead><tr>'+head.map(v=>'<th>'+v+'</th>').join('')+'</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map(v=>'<td>'+v+'</td>').join('')+'</tr>').join('')+'</tbody></table>'
function xy(r,t){return [210+r*Math.cos(t*Math.PI/180),176-r*Math.sin(t*Math.PI/180)]}
function line(a,b,c,w=1){return '<path d="M'+a+'L'+b+'" stroke="'+c+'" stroke-width="'+w+'"/>'}
function txt(x,y,s,cls=''){return '<text class="'+cls+'" x="'+x+'" y="'+y+'" text-anchor="middle">'+s+'</text>'}
function arc(r,a,b,col,w){return '<path d="M'+xy(r,a)+' A'+r+' '+r+' 0 0 0 '+xy(r,b)+'" stroke="'+col+'" stroke-width="'+w+'" fill="none"/>'}
function draw(){
 const street=$('kind').value==='street',t=+$('stage').value,m=street?3:160
 const b=street?t-1:Math.floor((t-1)/32),row=data.snap.find(z=>z.kind===$('kind').value&&z.b===b)
 const ranges=!t?[[0,0],[0,0],[0,0]]:street?[0,2,3].map(n=>[row['c'+n]-row['w'+n]/2,row['c'+n]+row['w'+n]/2]):data.avg[t-1]
 $('stageText').textContent=street?'Stage '+t+' / '+m:fmt(t*256)+' visits'
 $('quality').textContent=!t?'Start':(street?['95%','70%','95%']:['95%','63%','95%','95%','55%'])[b]+' inspector'
 const title=!t?'Before any observations':(street?['Reliable inspector','Quality falls','Quality returns']:['Centered opportunity','Value contracts','Best direction shifts +2.5°','Best direction shifts −2.5°','No profitable region'])[b]
 $('regionTitle').textContent=title
 let g='<svg viewBox="0 0 420 352" role="img" aria-label="Measured regions on the opinion clock">'
 for(const r of [85,123,142])g+='<circle cx="210" cy="176" r="'+r+'" stroke="#2c455b" fill="none"/>'
 for(let a=0;a<360;a+=5)g+=line(xy(a%30?137:131,a),xy(142,a),'#526a82',a%30?1:1.5)
 for(let a=0;a<360;a+=90)g+=line(xy(87,a),xy(149,a),'#49647c')+txt(...xy(164,a).map((v,k)=>v+4*k),a+'°')
 g+=txt(210,164,'CHECK REGIONS')+txt(210,193,t?'Learning':'Empty','hero')+txt(210,216,t?'32 STREAMS':'0° WIDTH')
 let bars=''
 for(let i=0;i<3;i++){
   const a=[45,225,315][i],n=[0,2,3][i],col=colors[i],[l,r]=ranges[i],c=(l+r)/2,w=r-l
   g+=line(xy(101,a),xy(150,a),'#73899f',1.2)
   g+=arc(123,a-15,a+15,'#294359',14)
   if(w>1e-7)g+=arc(123,a+l,a+r,col,14)
   g+=line(xy(109,a+c),xy(136,a+c),col,2)
   let [x,y]=xy(98,a)
   g+=txt(x,y+4,'n='+n)
   bars+='<div class="stat"><div class="row"><b class="'+style[i]+'">'+n+' surprise'+(n===1?'':'s')+'</b><span class="number">'+f(w)+'° wide</span></div><div class="track"><div class="segment '+style[i]+'" style="left:'+((l+15)/30*100)+'%;width:'+w/30*100+'%"></div></div><div class="row"><small>Start '+a+'°</small><span class="number">Shift '+sg(c)+'°</span></div></div>'
 }
 $('dial').innerHTML=g+'</svg>';$('bars').innerHTML=bars
 $('shapeNote').innerHTML=street?'<b>The main region shrank and reopened in all 32 streams.</b><p>The two rarer regions had much less evidence. Across all three blocks the adaptive policy made 322,884 fewer purchases and 39,129 more mistakes than the trained NGI 10 rule. Total cost rose 1.24%.</p>':'<b>Here the simulator deliberately changes which directions reward a check.</b><p>The learner sees only the selected outcome. A moving center can track the shift, but the measured regions overshoot. Drag through the full sequence to see the lag.</p>'
}
$('kind').onchange=()=>{const s=$('kind').value==='street';$('stage').max=s?3:160;$('stage').value=s?1:96;draw()}
$('stage').oninput=draw
for(const [b,v] of [['back',-1],['forward',1]])$(b).onclick=()=>{$('stage').value=+$('stage').value+v;draw()}
const names={shared:'Same varying inspector',synchronized:'Different, synchronized',independent:'Independent quality',opposite:'Opposite quality',lag:'One window apart',constant:'Constant quality',negative:'Reversed defaults',weak:'Weak defaults',zero:'No default advantage',traffic:'Shared traffic changes',bias:'Shared cue bias',detached:'Sudden detachment'}
for(const [k,name] of Object.entries(names))$('world').add(new Option(name,k))
for(let i=0;i<6;i++)$('history').add(new Option(i,i))
function wave(){
 const world=$('world').value,h=+$('history').value,size=+$('size').value
 const d=data.series.find(z=>z.h===h&&z.name===world),r=data.links.find(z=>z.name===world&&z.size===size)
 const x=i=>47+451*i/31,y=v=>212-v*2.3
 let g='<svg viewBox="0 0 520 300" role="img" aria-label="Reliability angles over 32 windows">'
 for(const v of [-20,0,20,40,60,80])g+=line([43,y(v)],[503,y(v)],'#30475b')+txt(21,y(v)+4,v+'°')
 for(const i of [0,7,15,23,31])g+=txt(x(i),287,i+1)
 for(const [j,v] of [d.a,d.b].entries())v.forEach((z,i)=>{
   if(z==null)return
   if(i&&v[i-1]!=null)g+=line([x(i-1),y(v[i-1])],[x(i),y(z)],colors[j],2)
   g+='<circle cx="'+x(i)+'" cy="'+y(z)+'" r="3.1" fill="'+colors[j]+'"><title>Window '+(i+1)+' · '+f(z)+'°</title></circle>'
 })
 $('waveTag').textContent='128 checks · example '+h
 $('wave').innerHTML=g+'</svg>'
 $('verdict').innerHTML='<small>Association test · '+size+' checks per adviser per window</small><div class="value mint">'+r.link+' / 512 linked</div><p>'+r.usable+' preparations had sufficient readings. '+(512-r.blindPaid)+' first inspections of B were withheld.</p><div class="stat"><small>Extra cost on B vs always checking</small><div class="value">'+sg(r.blindDiff,3)+' ± '+f(r.blindSE,3)+'</div><p>Mean and paired standard error. Lower is better. Each preparation required '+fmt(r.calibrationChecks)+' paid calibration visits, charged separately.</p></div><p>Example at 128 checks · '+(d.qualified?'movement score '+f(d.score)+' · '+(d.share?'link':'hold apart'):'insufficient angle evidence')+'</p>'
 $('motionNote').innerHTML='<b>'+names[world]+'</b><p>'+({
   shared:'Change to “Different, synchronized” without changing the paired history. The two inspectors have different identities but give identical angle records.',
   synchronized:'The inspector identities changed, yet every single observation matches the same-inspector experiment. The detector cannot tell the two situations apart.',
   bias:'Both inspectors stay at 70%. On tied roads a common shift in which direction they recommend mimics a change in quality.',
   detached:'The histories move together until the test. A then gets a weak inspector and B a strong one. Transferring distrust can now hurt.',
   weak:'A weak default makes the agreement signal too small to use reliably. The detector abstains.',
   zero:'When neither default has an advantage, the expected measurement vector vanishes.',
   lag:'The same quality sequence arrives one window late for B. The zero-lag test deliberately misses delayed links.',
   negative:'The angle is measured modulo a half-turn. Strong systematically reversed defaults can still supply information.',
   constant:'Even a genuinely common quality cannot be detected from co-movement when it stays fixed.'
 }[world]||'A link requires the changes to agree more closely in the current alignment than at every shifted alignment. Common movement alone does not prove identity.')+'</p>'
}
for(const id of ['history','world','size'])$(id).onchange=wave
$('cheap').innerHTML=table(['Histories / window','Mean checks per adviser','Shared links','False links'],[1,4,16].map(n=>{
 const [a,b]=data.sparse.filter(d=>d.plan==='invited'+n)
 return [n,f(a.checks/256/64),a.shifted+' / 256',b.shifted+' / 256']
}))
for(const r of data.trans)$('pair').add(new Option('History '+r.h,r.h))
function pair(){
 const row=data.trans[+$('pair').value]
 $('prior').textContent='B score '+f(row.prior,7)+' · word '+row.word
 for(const [j,id] of ['strong','weak'].entries()){
   const v=row[id+'Deg'],pay=row[id+'Paid'],route=row[id+'Route'],col=colors[j]
   let g
   // Map 0 through 60 degrees to a half dial, left to right.
   const pt=(radius,t)=>xy(radius,180-t*3)
   g='<svg viewBox="0 0 420 205" role="img" aria-label="Inspector angle '+f(v)+' degrees">'+arc(135,0,180,'#32495f',8)
   for(const a of [0,10,20,30,40,50,60]){
     g+=line(pt(123,a),pt(143,a),'#8faabd')
     const [x,y]=pt(161,a);g+=txt(x,y+5,a+'°')
   }
   g+=line([210,176],pt(133,30),'#acbdcf',1.4)+line([210,176],pt(133,v),col,4)
   g+='<circle cx="210" cy="176" r="6" fill="'+col+'"/></svg>'
   $(id).innerHTML='<small>A experienced '+(j?'70%':'95%')+' accuracy</small>'+g+'<div class="row"><b class="value '+style[j]+'">'+f(v,3)+'°</b><b>'+(pay?'Inspect':'Skip')+' · route '+(route>0?'+1':'−1')+'</b></div>'
 }
 $('pairNote').innerHTML='<b>'+(row.strongPaid!==row.weakPaid?'Same B opinion, different decision.':'Both decisions agree in this pair.')+'</b><p>The 30° cutoff was supplied. Below it, a random draw under 0.125 can still trigger a probe. This pair drew '+f(row.probe,4)+'. A changed the inspection decision in 25 of 32 pairs.</p>'
}
$('pair').onchange=pair
$('shuffle').innerHTML=table(['Inspector pattern','A-guided errors','Shuffled errors','Mistakes saved'],data.shuffle.slice(0,3).map(r=>[names[r.case],fmt(r.ownErrors),fmt(r.shuffledErrors),sg(r.shuffledErrors-r.ownErrors,0)]))
function price(){
 const cost=+$('cost').value;$('costText').textContent=f(cost)
 for(const r of data.price){
   const gain=r.paidArrival-r.skipArrival-cost
   $('world'+r.world).innerHTML='<div class="row"><h2>World '+r.world+'</h2><small>Estimated accuracy '+pct(r.q)+'</small></div>'+[['Checked',r.paidArrival],['Default road',r.skipArrival]].map(([name,v],i)=>'<div class="row"><p>'+name+' arrival rate</p><strong>'+pct(v)+'</strong></div><div class="meter '+style[i]+'"><i style="width:'+100*v+'%"></i></div>').join('')+'<div class="money '+style[+(gain<=0)]+'">'+sg(gain,3)+'</div><b>'+(gain>0?'Buy a check':'Keep the default')+'</b><p>Net gain per visit, using '+fmt(r.paid)+' purchases and '+fmt(r.withheld)+' randomly withheld checks.</p>'
 }
}
$('cost').oninput=price
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>document.querySelectorAll('nav button').forEach(v=>{v.setAttribute('aria-pressed',v===b);$(v.dataset.tab).hidden=v!==b}))
draw();wave();pair();price()
</script></body></html>
