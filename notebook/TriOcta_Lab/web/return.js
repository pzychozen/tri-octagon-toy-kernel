import {defaults,simulate,ledger,label,dist,az} from './return-flow.js'
import {gateStats,gatePair} from './return-gates.js'
import {scene,timing} from './return-draw.js'
import {cutoffs} from './return-identity.js'
const root=document.getElementById('returnLab')
const el=id=>document.getElementById('tr'+id),any=q=>[...root.querySelectorAll(q)]
const write=(id,text)=>{el(id).textContent=text}
const fmt=(a,d=2)=>Number.isFinite(a)?a.toFixed(d):'—'
const percent=(a,b)=>b?fmt(100*a/b)+'%':'—'
const count=x=>x.toLocaleString('en-US')
const entry=(id,key)=>'<div class="trRow"><span>'+key+'</span><b id="tr'+id+'">—</b></div>'
const drop=(id,title,list)=>'<label>'+title+'<select id="tr'+id+'">'+list.map(([key,name])=>'<option value="'+key+'">'+name+'</option>').join('')+'</select></label>'
const slide=(id,text,a,b,step=1)=>'<label class="trSlide">'+text+'<output id="trN'+id+'"></output><input type="range" min="'+a+'" max="'+b+'" step="'+step+'" id="tr'+id+'"></label>'
const camera=()=>({az:-.42,el:.51,zoom:1,shell:true,mesh:true,routes:true,focus:true,labels:true})
const modes=[['direct','Direct loop'],['rotate','Winding'],['selected','Z selection'],['exchange','Exchange']]
const explain={
 direct:'A packet leaves the top every five ticks and returns directly below. Gates and Z are bypassed.',
 rotate:'Same fixed departures. Set the turn to reach a different lower gap. Gates and Z are bypassed.',
 selected:'Z chooses the end and nearest gap. An eligible return takes priority over departure.',
 exchange:'The active end can send and receive together. Only a meeting at the same gap can flip a pole.'
}
const readers=[['relative','Relative shape'],['parity','Shape + known delay'],['bearing','Absolute bearing']]
const sizes=['period','origin','scale','offset','width','delay','spin']
let p={...defaults},cam=camera(),s,input,series,pos=0,playing=false,id,last,box,data,observer,drag,rangeMax
function markup(){
 root.innerHTML=`
 <div class="trHeader"><div><h1>Torus return</h1><p id="trRun"></p></div>
 <div class="trFlex"><button id="trSource">Use seed 24</button><button id="trLive">Current run</button><button id="trCSV">Export ledger ↓</button><button id="trReset">Reset</button></div></div>
 <div class="trModes">${modes.map(([m,title])=>'<button data-trmode="'+m+'">'+title+'</button>').join('')}<p id="trExplain"></p></div>
 <section class="trGrid">
  <aside class="panel trInputs">
   <h2>Flight</h2>
   ${slide('delay','Transit time',1,120)}${slide('spin','Turn per flight',-6,6)}
   <h3>Two contact geometries</h3>
   ${slide('scale','Inner scale',.78,.98,.001)}${slide('offset','Upper offset',0,60)}
   ${drop('mount','Upper motion',[['opposed','Counter-rotation'],['same','Co-rotation'],['shared','One shared radius']])}
   ${slide('period','Revolution',12,360)}${slide('origin','Start angle',0,59)}
   <h3>Control at the center</h3>
   ${drop('z','Recorded direction',[['Z_vec','Combined Z'],['Z_macro','Macro Z'],['Z_chiral','Chiral Z']])}
   ${slide('width','Gap tolerance',0,180)}
   ${drop('flip','Pole reversal',[['local','Meeting end only'],['both','Both ends'],['off','Disabled']])}
  </aside>
  <div class="trColumn">
   <div class="panel trVista">
    <div class="trFlex trPad"><div class="trFlex"><button id="trOrbit">Oblique</button><button id="trTop">Axial</button><button id="trSide">Side</button></div><span class="trDim" id="trNow"></span></div>
    <div class="trStage"><canvas id="trScene" aria-label="Six triangular ports on the shell, two end rings, a waist and the torus carrying packets"></canvas><div id="trEvent"></div></div>
    <div class="trFlex trChecks">${[['shell','Torus'],['mesh','Panels'],['focus','Rings'],['routes','Paths'],['labels','Labels']].map(([a,b])=>'<label><input data-trcam="'+a+'" type="checkbox" checked>'+b+'</label>').join('')}<span class="trDim">Drag to orbit</span></div>
    <div class="trFlex trPlayer"><button id="trPlay">▶ Play</button><button id="trMinus" aria-label="Previous tick">‹</button><input id="trSeek" type="range" step="1" min="0" aria-label="Replay tick"><button id="trPlus" aria-label="Next tick">›</button>
     <select id="trSpeed" aria-label="Playback speed"><option value="1">1 / s</option><option value="4" selected>4 / s</option><option value="15">15 / s</option><option value="60">60 / s</option></select></div>
   </div>
   <div class="panel trTime">
    <div class="trFlex trBetween"><h2>Contact history</h2><div class="trFlex"><button id="trJump">Next return</button><button id="trFlip">Next flip</button></div></div>
    <canvas id="trTrack" aria-label="Timeline of windows, launches, arrivals and pole reversals"></canvas>
    <p><span class="trUp">● Upper</span> &nbsp; <span class="trDn">● Lower</span> &nbsp; <span class="trGood">● Accepted</span> &nbsp; <span class="trHot">● Rejected / flip</span> &nbsp; ● Blocked or unreadable</p>
   </div>
  </div>
  <aside class="trColumn">
   <div class="panel trCard">
    <div class="trFlex trBetween"><h2>Polarity</h2><span id="trFlag"></span></div>
    <div class="trPoles"><div class="trUp">Upper<b id="trUpper"></b></div><div class="trDn">Lower<b id="trLower"></b></div></div>
    ${entry('Dir','Z bearing')}${entry('Out','Departure')}${entry('In','Arrival')}${entry('Verdict','Decision')}
    <p id="trRecent"></p>
   </div>
   <div class="panel trCard">
    <h2>Returning signal</h2>
    ${drop('reader','Comparison',readers)}
    ${drop('payload','Packet contents',[['own','Own geometry'],['shift','Cycle channel labels'],['silent','No signature']])}
    ${entry('Threshold','Cutoff')}${entry('Score','Last measured score')}
    <div class="trMeter"><i id="trMeter"></i></div><p id="trDecisions"></p>
   </div>
   <div class="panel trCard">
    <div class="trFlex trBetween"><h2>Packet ledger</h2><span class="trDim">To cursor</span></div>
    ${entry('Sent','Sent')}${entry('Flight','In flight')}${entry('Back','Accepted / rejected')}${entry('Lost','Blocked / unreadable')}${entry('Pair','Same / other gap')}${entry('Balance','Unaccounted')}
   </div>
  </aside>
 </section>
 <div class="trResults">
  <section class="panel trCard">
   <div class="trFlex trBetween"><h2>Six plus six</h2><button id="trStandard">Try 30°</button></div>
   <div id="trWheel"></div><div id="trFraction"></div><p id="trWarning"></p>
   <div class="trFlex"><button id="trShared">One radius</button><button id="trMiss">Miss every opening</button></div>
  </section>
  <section class="panel trCard">
   <div class="trFlex trBetween"><h2>Full replay</h2><button id="trCompare">Read last tick</button></div>
   <div id="trTotals"></div>
   <p>Each packet carries one accounting unit. The match compares the returned signature with the receiver now. A blocked packet never reaches that comparison.</p>
  </section>
 </div>
 <div class="panel trCard trStudy">
  <div class="trFlex trBetween"><h2>What did the reversal change?</h2><div class="trFlex"><button id="trBase">Start at 0°</button><button id="trShift">Start at 30°</button></div></div>
  <p>Same run, same departures. The buttons restore the Exchange defaults and change the starting angle. The 30° offset between the two ends stays fixed.</p>
  <div id="trEffect"></div><p id="trPairing"></p>
 </div>
 <div class="panel trCard trStudy">
  <div class="trFlex trBetween"><h2>Does the clock recognize itself?</h2><span class="trDim">Held-out trials · 48 pairs</span></div>
  <p>Each row compares 27,648 genuine packets with as many same-age packets from a different seed. Delays of 5, 15 and 30 updates are pooled. Choose a test to apply its rule in the replay.</p>
  <div id="trBench"></div><p>The parity correction needs the transit delay. Absolute bearing needs a shared phase reference. An exact copy of a payload produces the same decision. A match shows compatibility and cannot authenticate origin.</p>
 </div>
 <div class="panel trCard trStudy">
  <div class="trFlex trBetween"><h2>Which openings carry a message?</h2>${drop('trial','',[['pilot','NGI 14 · supplied cue'],['trit','NGI 15 · no cue'],['uncued','NGI 16 · no cue'],['capped','NGI 16 · equal realized access']])}</div>
  <p>Separate spring experiment · 192 histories × 1,200 signs per row. These routes use vertex clearance on 37 sites. The arc windows above measure a different contact condition.</p>
  <div id="trPackets"></div><p id="trLimit"></p>
 </div>
 <details class="panel trCard trStudy"><summary>Geometry, clock assumptions and controls</summary>
 <p>The six ports are the centroids of the missing triangles on the welded rim. Each port connects radially to the outer torus, then follows its outside to the opposite end. One signed spin unit advances by 120° per flight. The winding sign uses the departure pole and stays fixed in transit. The twelve colored markers on the outer rim show the observer clock.</p>
 <p>For Z modes, one tick is one saved native sample. The gate is sampled at the displayed turn speed. Only the end matching the sign of the selected Z component can be active. The closest azimuthal gap emits within tolerance, choosing the next sector at a tie. A return needs an open end and its own gap within the same tolerance. Missing, tiny or nonfinite Z components leave the gate inactive. The combined and chiral vectors can point away from the macro direction.</p>
 <p>The exchange test reverses the pole instantly when an eligible incoming packet reaches the exact gap emitting on that tick. A different gap gives simultaneous exchange without a flip. This meeting is independent of the later recognition result. Local reversal changes one end, paired reversal changes both. The letters N and S denote the orientation of the top and bottom of each small ring. Polarity is an added routing bit. No physical magnetic reversal is implied.</p>
 <p>Widths use two independently fitted copies of the arc test unless the shared-radius control is selected. No octagonal panel is cut to implement this. Closures, unreadable returns and rejections leave the observer. There is no retry or energy fed back to TORMENT. The ledger counts ideal packets, with no physical energy conversion. The source and native equations remain read-only.</p>
 </details>`
}
const knobs=()=>{for(const k of sizes){
 el(k).value=p[k]
 write('N'+k,k==='scale'?fmt(p[k],3):k==='spin'?(p.spin*120)+'°':k==='period'||k==='delay'?p[k]+' ticks':p[k]+'°')
 }
 for(const k of ['z','payload','reader','flip'])el(k).value=p[k]
 el('mount').value=p.shared?'shared':p.reverse?'opposed':'same'
 const fixed=['direct','rotate'].includes(p.mode)
 for(const k of ['z','width','mount','period','origin','offset','scale'])el(k).disabled=fixed
 el('spin').disabled=p.mode==='direct';el('flip').disabled=p.mode!=='exchange'
 any('[data-trmode]').forEach(b=>b.classList.toggle('selected',b.dataset.trmode===p.mode))
 write('Explain',explain[p.mode])
}
function table(cols,rows){return '<div class="trTable"><table><thead><tr>'+cols.map(c=>'<th>'+c+'</th>').join('')+'</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map(x=>'<td>'+x+'</td>').join('')+'</tr>').join('')+'</tbody></table></div>'}
function packets(){
 if(!data)return
 const k=el('trial').value,num=v=>v==null?'—':fmt(v)+'%'
 const pilot=k==='pilot'
 el('Packets').innerHTML=table(['Routing','Coverage','If heard','Missed','Active ticks','Changes / turn','Overall',...(pilot?['Fresh','10× noise']:[])],
   data[k].map(q=>[q.label,num(q.coverage),num(q.seen),num(q.unseen),num(q.active),fmt(q.changes,1),'<b>'+num(q.accuracy)+'</b>',...(pilot?[num(q.fresh),num(q.noisy)]:[])]))
 write('Limit',pilot?'The lower-only spring heard 47,896 of 230,400 messages. It missed contact on 99.21% of errors. Twelve-way timing permutes slots artificially.':
 k==='capped'?'1,500 active ticks per history. Turning and offsetting alone has almost no advantage here. Trimming contact to the center of each run improves accuracy over the lower reference.':
 'Extra openings also use more active ticks. Compare the equal-access control. The center switch uses signed clearance difference, which preserves the same ordering as the toy force.')
}
function results(){
 const f=s.last
 write('Threshold',fmt(cutoffs[p.reader],3))
 el('Totals').innerHTML=table(['Quantity','Count'],[['Launched / still in flight',f.sent+' / '+f.flying],['Reached an active gap',f.arrived-f.blocked],['Matched / tested',f.received+' / '+(f.received+f.rejected)],['Cyclic control matched / tested',f.cycles+' / '+f.stored],['Same gap / different gaps',f.meet+' / '+f.separate],['Reversals',f.flips]])
 if(p.mode==='exchange'){
   const control=p.flip==='off'?s:simulate(series,{...p,flip:'off'})
   let redirected=0,gains=0,losses=0
   for(const v of s.frames){
      const base=control.frames[v.t]
      if(v.out?.dest!==base.out?.dest)redirected++
      if(v.inReach&&!base.inReach)gains++
      if(!v.inReach&&base.inReach)losses++
   }
   const row=(name,q)=>[name,q.sent,q.arrived-q.blocked,q.received,q.rejected,q.unknown,q.flips]
   el('Effect').innerHTML=table(['Pole rule','Launched','Eligible','Accepted','Rejected','Unreadable','Reversals'],[
     row('Fixed',control.last),row(p.flip==='off'?'Fixed (selected)':p.flip==='both'?'Both ends':'Meeting end',f)])
   write('Pairing',redirected+' redirected · '+gains+' newly eligible · '+losses+' lost. Eligibility tests arrival at an active gap. Acceptance also requires a signature match.')
 }else{
   el('Effect').replaceChildren()
   write('Pairing','Select Exchange to compare reversals with fixed poles.')
 }
 const z=gateStats(p.scale,p.offset,p.reverse),N=1440
 let bars=''
 const masks=Array.from({length:N},(_,i)=>gatePair((i+.5)/4,p.scale,p.offset,p.reverse,p.shared).mask)
 for(const [j,bit] of [2,1].entries()){
  for(let i=0;i<N;i++)if(masks[i]&bit){
   let start=i
   while(i+1<N&&(masks[i+1]&bit))i++
   bars+='<rect fill="'+(bit===2?'#ffb878':'#72cef9')+'" x="'+start+'" y="'+(j*55+4)+'" width="'+(i-start+1)+'" height="43" rx="3"/>'
  }
 }
 const hits=s.frames.filter(q=>q.g.any).length
 const openings=p.shared?masks.filter((m,i)=>m&&!masks[(i+N-1)%N]).length||+masks.every(Boolean):z.windows
 const fraction=p.shared?masks.filter(Boolean).length/N:z.union
 el('Wheel').innerHTML='<svg viewBox="0 0 1440 125" role="img" aria-label="Upper and lower windows over one rotation"><rect width="1440" height="110" fill="#09131f"/>'+bars+'</svg><div class="trFlex trBetween"><span>0°</span><span>90°</span><span>180°</span><span>270°</span><span>360°</span></div>'
 write('Fraction',openings+' windows · '+(p.shared?'≈ ':'')+fmt(fraction*100)+'% of a turn')
 write('Warning','Sampled open on '+percent(hits,s.n)+' of recorded ticks, before Z selection. '+(p.shared?'One common radius must fit both. Sampled on a 0.25° grid.':'Upper in orange, lower in blue. A 30° tick can hit every center or miss them all.'))
 el('Flip').disabled=!s.flips.length;el('Jump').disabled=!f.arrived
}
function paint(){
 if(!s||root.hidden)return
 const k=Math.floor(pos),f=s.frames[k]
 scene(el('Scene'),input.mesh,s,pos,cam)
 box=timing(el('Track'),s,pos)
 write('Now','Tick '+k+' / '+(s.n-1)+' · '+fmt(f.theta,1)+'°')
 el('Seek').value=k
 const pole=x=>x>0?'N ↑ S':'S ↓ N'
 write('Upper',pole(f.upper));write('Lower',pole(f.lower))
 write('Flag',f.flips+(f.flips===1?' flip':' flips'))
 write('Event',f.flip?'Pole reversal · '+label(f.out.side,f.out.j):f.meeting?'Meeting · flip off':f.parallel?'Exchange · two gaps':f.due?'Return · '+f.verdict:f.out?'Leaving '+label(f.out.side,f.out.j):f.g.any?'Window open':f.flying?'In transit':'No active flight')
 el('Event').classList.toggle('trFlip',f.flip)
 write('Dir',f.Z.valid?fmt(f.Z.angle,1)+'° · '+(f.Z.side>0?'upper':'lower'):'Inactive')
 write('Out',f.out?label(f.out.side,f.out.j)+' → '+label(-f.out.side,f.out.dest):'—')
 write('In',f.due?label(-f.due.side,f.due.dest)+' from #'+f.due.t:'—')
 write('Verdict',({blocked:'Blocked',unknown:'Unreadable',received:'Accepted',rejected:'Rejected'})[f.verdict]||'—')
 write('Recent',f.flips?'Last reversal at tick '+s.flips[f.flips-1]+'.':'No reversal so far.')
 const recent=s.readings[f.received+f.rejected-1]
 write('Score',recent?fmt(recent.score,4):'—')
 el('Meter').style.width=(recent?100*recent.score:0)+'%'
 write('Decisions',recent?'Tick '+recent.t+' · '+(recent.verdict==='received'?'Accepted':'Rejected')+' · '+percent(f.received,f.received+f.rejected)+' accepted to date.':'No readable return yet.')
 for(const [id,val] of Object.entries({Sent:f.sent,Flight:f.flying,Back:f.received+' / '+f.rejected,Lost:f.blocked+' / '+f.unknown,Pair:f.meet+' / '+f.separate,Balance:f.sent-f.blocked-f.unknown-f.flying-f.rejected-f.received}))write(id,val)
}
let request=0
function resetScene(){cam=camera();any('[data-trcam]').forEach(x=>x.checked=true)}
function replay(jump=false){
 if(!series?.t?.length)return
 pause()
 s=simulate(series,p)
 s.readings=s.events.filter(e=>e.score!=null)
 rangeMax=s.n-1
 if(jump)pos=s.flips[0]??s.events.find(e=>e.due)?.t??Math.min(20,rangeMax)
 pos=Math.min(pos,rangeMax)
 el('Seek').max=rangeMax
 knobs();results();paint()
}
function go(k){pause();pos=Math.max(0,Math.min(rangeMax,k));paint()}
function step(ms){
 if(!playing||root.hidden)return pause()
 if(last)pos=Math.min(rangeMax,pos+Math.min(.08,(ms-last)/1000)*+el('Speed').value)
 last=ms;paint()
 if(pos>=rangeMax)pause()
 else id=requestAnimationFrame(step)
}
export function pause(){playing=false;last=null;cancelAnimationFrame(id);if(el('Play'))write('Play','▶ Play')}
function use(run){
 if(!run?.series?.t?.length){write('Run','Choose a completed run or load seed 24.');return}
 series=run.series
 const L=series.t.length
 write('Run','Seed '+(run.params?.seed??'—')+'  ·  '+count(Math.min(L,5000))+(L>5000?' of '+count(L):'')+' samples  ·  Read-only replay')
 replay(true)
}
async function seed(){
 const q=++request
 try{const run=await input.api('files/20261224-221506-46baac/result.json');if(q===request&&!root.hidden)use(run)}
 catch{if(q===request)input.notice('Bundled seed 24 is unavailable. Choose a saved Observatory run.')}
}
function bind(){
 any('[data-trmode]').forEach(b=>b.onclick=()=>{p.mode=b.dataset.trmode;replay(true)})
 for(const k of sizes)el(k).oninput=()=>{p[k]=+el(k).value;replay()}
 for(const k of ['z','flip','reader','payload'])el(k).onchange=()=>{p[k]=el(k).value;replay()}
 el('mount').onchange=()=>{p.shared=el('mount').value==='shared';p.reverse=el('mount').value!=='same';replay()}
 el('Source').onclick=seed;el('Live').onclick=()=>{++request;use(input.run)}
 el('Play').onclick=()=>{if(playing)return pause();if(pos>=rangeMax)pos=0;playing=true;write('Play','Ⅱ Pause');id=requestAnimationFrame(step)}
 el('Minus').onclick=()=>go(Math.ceil(pos)-1)
 el('Plus').onclick=()=>go(Math.floor(pos)+1)
 el('Seek').oninput=e=>go(+e.target.value)
 el('Reset').onclick=()=>{p={...defaults};resetScene();replay(true)}
 el('Jump').onclick=()=>go((s.events.find(e=>e.t>pos&&e.due)??s.events.find(e=>e.due)).t)
 el('Flip').onclick=()=>go(s.flips.find(t=>t>pos)??s.flips[0])
 el('Track').onclick=e=>go(box.lo+Math.min(box.count-1,Math.max(0,Math.floor((e.offsetX-box.x0)/box.dx))))
 for(const [k,opts] of [['Standard',{}],['Base',{}],['Shift',{origin:30}],['Miss',{origin:15}],['Shared',{shared:true}]])el(k).onclick=()=>{p={...defaults,...opts};replay(true)}
 for(const [k,a,e] of [['Orbit',-.42,.51],['Top',0,Math.PI/2],['Side',0,0]])el(k).onclick=()=>{cam.az=a;cam.el=e;cam.zoom=1;paint()}
 any('[data-trcam]').forEach(b=>b.onchange=()=>{cam[b.dataset.trcam]=b.checked;paint()})
 el('trial').onchange=packets
 const c=el('Scene')
 c.onpointerdown=e=>{drag=e;c.setPointerCapture(e.pointerId)}
 c.onpointermove=e=>{
  if(!drag)return
  cam.az+=(e.clientX-drag.clientX)*.009;cam.el=Math.max(-1.571,Math.min(1.571,cam.el+(e.clientY-drag.clientY)*.009))
  drag=e;paint()
 }
 c.onpointerup=c.onpointercancel=c.onlostpointercapture=()=>{drag=null}
 c.onwheel=e=>{e.preventDefault();cam.zoom=Math.max(.5,Math.min(2.4,cam.zoom*Math.exp(-e.deltaY*.001)));paint()}
 el('CSV').onclick=()=>{
  const b=new Blob([ledger(s)],{type:'text/csv'}),u=URL.createObjectURL(b),a=document.createElement('a')
  a.href=u;a.download='return-'+p.mode+'-'+p.period+'ticks.csv';a.click();setTimeout(()=>URL.revokeObjectURL(u),1200)
 }
 observer=new ResizeObserver(paint);observer.observe(c)
}
async function load(){
 try{
  data=await input.api('return-results.json')
  packets()
  el('Bench').innerHTML=table(['Rule','Own accepted','Other seed accepted','Balanced accuracy'],readers.map(([k,t])=>{
    const row=data.identity[k]
    return ['<button data-test="'+k+'">'+t+'</button>',percent(row.own,27648),percent(row.foreign,27648),fmt(row.balanced,2)+'%']
  }))
  any('[data-test]').forEach(b=>b.onclick=()=>{p.reader=b.dataset.test;replay();el('reader').scrollIntoView({block:'center'});el('reader').focus()})
 }catch(err){write('Limit','Archived comparisons unavailable · '+err.message)}
}
export function open(arg){
 input=arg
 if(!el('Scene')){markup();bind();load()}
 el('Live').disabled=!arg.run?.series
 if(arg.run?.series){++request;use(arg.run)}else seed()
}
