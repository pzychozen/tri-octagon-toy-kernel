import {defaults,stability,bundle,atGrid,range,opposed,spatialError,correct,trace} from './focus-field.js'
import {fit,panelDistance} from './focus-fit.js'
import {reading,scan} from './focus-run.js'
import {diagram,drawMap,mapBox,tones} from './focus-draw.js'
const D=panelDistance, root=document.getElementById('focus')
const by=k=>root.querySelector('#tf'+k),all=s=>[...root.querySelectorAll(s)]
const fmt=(x,n=3)=>Number.isFinite(x)?(Math.abs(x)<1e-10?0:x).toFixed(n):'—'
const pct=x=>Number.isFinite(x)?fmt(x*100,3)+'%':'—'
const labels={focus:'One local focus',radial:'Sideways spread',axial:'Axial split',marginal:'Flat to second order',displaced:'Center displaced',unstable:'Unstable center'}
const presets=[
 ['One focus',{}],['Ring of foci',{strength:.00175}],['Twin foci',{strength:.008}],
 ['No waist field',{strength:0}],['Unequal ends',{tilt:.08}],['Outside basin',{launch:.13}],
 ['45° double contact',{R:.41,a:.06,H:.35,r:D*(2-Math.SQRT2),b:D*(Math.SQRT2-1),q:0,g:0}],
 ['Point tips',{q:0,g:0}],['Sketch only',{}]
]
const params=[
 ['r','Waist radius',.052,.244,.001],['b','Waist tube',.006,.122,.001],
 ['strength','Waist strength',0,.08,.00001],['R','End radius',.15,.45,.001],
 ['a','End tube',.01,.09,.001],['H','Half height',.2,.56,.001],
 ['q','Core radius',0,.055,.001],['g','Half tip gap',0,.08,.001],
 ['tilt','End imbalance',-.25,.25,.005],['launch','Launch distance',.005,.24,.001]
]
const fields=rows=>rows.map(([k,title,lo,hi,step])=>'<label class="tfRange">'+title+'<output id="tfOut'+k+'"></output><input type="range" aria-label="'+title+'" id="tfIn'+k+'" min="'+lo+'" max="'+hi+'" step="'+step+'"></label>').join('')
const item=(id,label)=>'<div class="tfPair">'+label+'<b id="tf'+id+'"></b></div>'
const set=(id,value)=>by(id).textContent=value
let p={...defaults},ui={az:.68,el:.29,zoom:1,plane:'orbit',sphere:true,shell:true,force:true}
let mesh,run,summary,cursor,source,probes,live=false,frame,then=0,time=.8,drag,lastRun
function markup(){
 root.innerHTML=`
 <div class="tfHeader"><div><h1>Torus focus</h1><p>Three directions, one meeting region · width of one octagon = 1</p></div>
 <div class="tfTools"><span class="tfTag">Isolated observer</span><button id="tfExport">Export scan ↓</button><button id="tfReset">Reset</button></div></div>
 <section class="tfLayout">
 <div class="panel tfInputs">
   <h2>Experiment</h2>
   <label class="tfSelect">Configuration<select id="tfPreset">${presets.map(([s],i)=>'<option value="'+i+'">'+s+'</option>').join('')}<option value="custom" disabled>Custom</option></select></label>
   <h3>Central torus</h3>${fields(params.slice(0,3))}
   <button id="tfTune" title="Make the local radial and axial curvatures equal">Balance restoring slopes</button>
   <h3>Upper &amp; lower rings</h3>${fields(params.slice(3,6))}
   <h3>Meeting region</h3>${fields(params.slice(6))}
 </div>
 <div class="tfMid">
  <div class="panel tfScene">
    <div class="tfTop"><div id="tfViews"><button data-plane="orbit">3D</button><button data-plane="section">Your sketch</button><button data-plane="core">Waist</button></div><button id="tfCamera">↺ View</button></div>
    <div class="tfFigure"><canvas id="tfDrawing" aria-label="Opposed cones, three torus sections and test paths"></canvas>
    <span id="tfHint"></span><span class="tfTick" id="tfTick"></span></div>
    <div class="tfChecks"><label><input type="checkbox" id="tfForce" checked> Pressure</label><label><input type="checkbox" id="tfShell" checked> Folded shell</label><label><input type="checkbox" id="tfSphere" checked> Close sphere</label></div>
    <div class="tfPlay"><button id="tfPlay">▶ Trace</button><input aria-label="Probe time" type="range" min="0" max="800" step="1" id="tfTime"><button id="tfOrbit">Spin</button></div>
  </div>
  <div class="panel tfMap">
   <div class="tfTop"><h2>Size × strength</h2><span>97 × 73 · equal ends</span></div>
   <canvas id="tfMap" aria-label="Local stability by waist radius and log pressure. Select a point to test it."></canvas>
   <div class="tfLegend"><span style="--c:#607de0">Spread</span><span style="--c:#42cfbd">Focus</span><span style="--c:#f1ae68">Split</span><span style="--c:#233448">Dim · outside fit</span></div>
   <p id="tfMapNote">Pick a cell · waist radius → &nbsp; log strength ↑</p>
  </div>
 </div>
 <div class="tfDetails">
   <div class="panel tfOutput">
    <h3>Proposed pressure field</h3><div id="tfState"></div><p id="tfWhy"></p>
    ${item('Kx','Radial curvature')}${item('Kz','Axial curvature')}${item('Band','Focus interval')}${item('Hits','Inside core at τ = 0.8')}${item('Extent','Farthest final probe')}
    <p id="tfCaveat"></p>
   </div>
   <div class="panel tfOutput">
    <div class="tfTop"><h2>Geometric fit</h2><span id="tfFit"></span></div>
    ${item('Bore','Bore radius')}${item('Angle','Cone half-angle')}${item('Cone','Cone clearance')}${item('Bound','Sphere clearance')}${item('Panel','Waist to panel')}
    <p>End tubes touch the cone rims. The close sphere is a reference. The ends may cross panel planes.</p>
   </div>
   <div class="panel tfOutput">
    <div class="tfTop"><h2>Recorded triad</h2><span id="tfSample"></span></div>
    <p id="tfSource"></p><input id="tfFrame" aria-label="Read-only source sample" type="range" min="0">
    <div class="tfJumps"><button id="tfMatch">#554</button><button id="tfPeak">Peak</button><button id="tfSplit">Contrast</button></div>
    ${item('Share','Balanced mode')}${item('Lock','Phase alignment')}${item('Offset','Directional imbalance')}${item('Delta','Dominance Δ')}
    <p id="tfRunNote"></p><label class="tfCheck"><input type="checkbox" id="tfWeight"> Scale launches by |Ω|</label>
   </div>
 </div>
 </section>
 <div class="panel tfMag">
   <div class="tfTop"><h2>Opposed drives · magnetic comparison</h2><span class="tfTag">Frozen phase</span></div>
   <div class="tfMagGrid">
   <div><p>Freeze the two end strengths at 1 + x and 1 − x. Swap them. Which measurement sees the direction change?</p>
   <div class="tfTools"><button id="tfOppose">+10%</button><button id="tfFlip">Swap ends</button><button id="tfZero">Reset to 1</button></div></div>
   <div>${item('Drive','Upper / lower')}${item('Product','Relative coupling')}${item('ForceZ','Center force z')}${item('Linear','Linear shift z')}</div>
   <div>${item('Matched','Equal pair, same product')}${item('Norm','Field RMS error')}${item('Norm2','After equalizing')}${item('Return','Equalized center')}</div>
   </div>
   <p id="tfMagNote"></p>
   <div class="tfTop tfFeedback"><h2>Recenter at fixed coupling</h2><select id="tfPolicy" aria-label="Center correction">
    <option value="sign">Use center direction</option><option value="badFirst">First reading reversed</option><option value="deadband">Ignore |force| below 0.5</option><option value="wideStep">Fixed step</option><option value="wrongSign">Inverted direction</option><option value="unchanged">No correction</option><option value="equal">Direct equalization</option>
   </select></div>
   <div class="tfMagGrid">
    <div><label class="tfRange">Correction steps <output id="tfStepsOut">12</output><input type="range" min="0" max="12" value="12" id="tfSteps"></label></div>
    <div>${item('PostDrive','New upper / lower')}${item('PostForce','Residual force z')}</div>
    <div>${item('PostHits','Inside core at τ = 0.8')}${item('PostDist','Farthest probe')}</div>
   </div>
   <p>Separate replay with six equal launches. At each step the stronger end can be reduced while its partner increases. The step halves each time. Select +10% above, then try reversing only the first reading. The main scene stays at the original setting.</p>
 </div>
 <details class="panel tfHelp"><summary>How the experiment works · assumptions and controls</summary>
 <div><h2>Three different questions</h2>
 <p>The two large rings and the small waist are horizontal, with a shared vertical axis. Your sketch shows the cut through that axis. The inward cones meet at a point when core radius and gap are zero. Three colored generators are spaced 120° apart. The cone rims touch the inner equators of the end rings, whose crowns extend above and below them. Ring sizes are adjustable hypotheses.</p>
 <p>Pressure adds a toy law. Each ring contributes its strength times the circular mean of 1/(distance² + tube radius²). Probes follow the negative gradient with damping and no inertia. Ring surfaces are soft. They do not reflect probes. Press <b>Sketch only</b> in the menu for pure geometry. The section arrows show force direction only. A positive pair of curvatures at an equilibrium supports a local minimum. A flat curvature needs higher orders.</p>
 <p>The map assumes equal ends and analyzes the center only. Clicking a cell restores equal ends. Strength is relative to one end ring. Dim columns miss at least one geometric fit test. The six tracers start along paired 45° rays on three bearings. Upper and lower tracks overlap by symmetry in the section. The terminal count uses a core tolerance of 0.00001 when testing a point. Leaving the cylinder at the outer radial or axial extent ends a trace. This boundary convention supplies no physical loss fraction.</p>
 <p>The magnetic comparison adapts the opposed drives from the adaptive field paper. The coupling product loses the sign of the imbalance. The comparison uses the original unmodulated vector field as its target on a 257-point ball of radius min(0.04, bore, height − end tube). Only the two end drives change. Equalizing to √(1 − x²) preserves the same product and cancels the center force. This counterfactual is shown in the last column. The traced path always uses the current end strengths. No magnetic field in tesla or physical trapping is inferred.</p>
 <p>The run panel uses Ω directly. Balanced mode = |Ω₀ + Ω₁ + Ω₂|² / (3 Σ|Ωⱼ|²). Directional imbalance uses the three magnitudes at fixed 120° bearings. Δ is macro alignment minus chiral alignment. An unresolved vector yields no directional comparison. Launch weighting is optional and scales the six starting distances by magnitude divided by mean magnitude. It never changes the recorded run or curvature map.</p>
 <p>Press <b>Contrast</b> to find the largest directional imbalance among samples with at least 99% phase alignment. The local scrubber is independent of the Observatory. Times here are dimensionless probe times. No frequency, energy supply or return into the native kernel is implied.</p></div></details>`
}
function feedback(){
 const steps=+by('Steps').value,policy=by('Policy').value
 const a=correct(p,policy,steps),valid=ui.force&&fit(p).valid
 set('StepsOut',policy==='equal'||policy==='unchanged'?'—':steps)
 by('Steps').disabled=!valid||policy==='equal'||policy==='unchanged'
 const d=p.launch/Math.SQRT2
 const paths=valid?[1,-1].map(j=>trace(a.normalized,d,j*d,{T:.8*a.gain,dt:.001,save:false})):[]
 set('PostDrive',valid?fmt(a.upper,5)+' / '+fmt(a.lower,5):'—')
 set('PostForce',valid?fmt(a.zForce,6):'—')
 set('PostHits',valid?3*paths.filter(t=>t.inside).length+' / 6':'—')
 set('PostDist',valid?fmt(Math.max(...paths.map(t=>t.distance)),6):'—')
}
function report(){
 feedback()
 const f=fit(p),s=stability(p),enabled=ui.force,valid=f.valid&&enabled
 const yes=x=>valid?x:'—'
 const v=opposed(p),err=spatialError(p)
 const pair=fmt(1+p.tilt)+' / '+fmt(1-p.tilt)
 set('Drive',pair);set('Product',fmt(v.c,5));set('ForceZ',yes(fmt(v.atCenter,5)))
 set('Linear',yes(fmt(v.linearShift,5)));set('Matched',fmt(v.m,5)+' each')
 set('Norm',yes(fmt(err?.before,5)));set('Norm2',yes(fmt(err?.after,5)))
 set('Return',yes(v.afterStable?'Local focus':'No positive test'))
 by('Flip').disabled=!p.tilt
 set('MagNote',!valid?'Turn pressure on with a valid waist to compare fields.':
  'The product is blind to a swap. RMS compares the toy force to the original equal ends. The shift is a local estimate. All values are dimensionless.')
 const why={focus:'Small displacements are restored in all three dimensions.',radial:'The center pushes sideways. A circular set of stopping points is possible.',axial:'The waist pushes away from the midplane. Test for two axial endpoints.',displaced:'Unequal end strengths move the equilibrium away from the origin.',marginal:'One curvature is flat. Higher orders decide stability.',unstable:'The center has no quadratic confinement.'}
 set('State',!f.valid?'Tube too thick':enabled?labels[s.state]:'Geometry only')
 by('State').style.color=!f.valid?'#ff91a1':enabled?tones[s.state]:'#acbfd7'
 set('Why',!f.valid?'Reduce the waist tube below its radius.':enabled?why[s.state]:'The aperture restricts the space. No steering rule is active.')
 set('Kx',yes(fmt(s.radial,2)));set('Kz',yes(fmt(s.axial,2)))
 set('Band',yes(s.hi>Math.max(s.lo,0)?fmt(Math.max(s.lo,0),5)+' – '+fmt(s.hi,5):'None'))
 set('Hits',yes(probes.hits+' / 6'));set('Extent',yes(fmt(probes.largest,6)))
 set('Caveat',!valid?'':probes.escapes?probes.escapes+' probes left the test cylinder.':s.state==='displaced'?'Interval assumes equal end strengths.':'Probe count and local stability are separate tests.')
 set('Fit',!f.valid?'Invalid':f.fits?'Sphere + waist ✓':f.clear?'Outside fit':'Overlap')
 by('Fit').style.color=f.fits?'#65e1ce':'#ffb37a'
 for(const [k,v] of Object.entries({Bore:f.hole,Cone:f.waistMargin,Bound:f.sphereMargin,Panel:f.shellMargin})){
   set(k,fmt(v,5));by(k).style.color=v< -1e-10?'#ff95a7':''
 }
 set('Angle',f.valid?fmt(f.halfAngle,2)+'°':'—')
 by('Tune').disabled=!f.valid||s.equal<=Math.max(0,s.lo)||s.equal>=s.hi||s.equal>.08||s.equal<range.minS
}
function sourceInfo(){
 const s=run?.series,r=reading(s,cursor)
 set('Source',s?'Seed '+run.params.seed+' · g '+run.params.g+' · t '+fmt(r.t,2):'Open a live run for comparison.')
 set('Sample',s?'#'+cursor:'—')
 by('Frame').max=Math.max(0,(s?.t?.length||1)-1);by('Frame').value=cursor
 by('Frame').disabled=!s;by('Weight').disabled=!r.valid
 by('Peak').disabled=!summary?.peakShare;by('Split').disabled=!summary?.peakImbalance;by('Match').disabled=!(s?.t.length>554)
 for(const [key,v] of [['Share',r.commonShare],['Lock',r.alignment],['Offset',r.imbalance]])set(key,pct(v))
 set('Delta',r.deltaValid?fmt(r.delta,4):'Unresolved')
 set('RunNote',s?summary.both+' / '+summary.valid+' meet 99% alignment and ≤5% imbalance. '+summary.all+' also meet |Δ| ≤0.05.':'Geometry works independently.')
 if(r.valid&&by('Weight').checked){
   const m=Math.max(...r.magnitudes),norm=r.magnitudes.reduce((a,v)=>a+v/m,0)
   return r.magnitudes.map(x=>3*(x/m)/norm)
 }
 return [1,1,1]
}
function draw(){
 if(root.hidden||!probes)return
 diagram(by('Drawing'),p,mesh,ui,probes,time)
 by('Time').value=Math.round(time*1000)
 set('Tick',ui.force?'τ '+fmt(time):'SECTION')
}
function refresh(){
 const w=sourceInfo()
 probes=bundle(p,w)
 report()
 for(const [k] of params){
   by('In'+k).value=k==='strength'?Math.round((1+999*Math.log(Math.max(range.minS,p.strength)/range.minS)/Math.log(1000)))*(p.strength?1:0):p[k]
   set('Out'+k,fmt(p[k],k==='strength'?6:3))
 }
 for(const [key,prop] of [['Force','force'],['Sphere','sphere'],['Shell','shell']])by(key).checked=ui[prop]
 all('[data-plane]').forEach(b=>b.classList.toggle('active',b.dataset.plane===ui.plane))
 const flat=ui.plane!=='orbit'
 by('Shell').disabled=flat
 by('Play').disabled=by('Time').disabled=!ui.force||!fit(p).valid
 set('Hint',flat?(ui.force?'Normalized force arrows':'Meridian section'):'Drag to orbit · Wheel to zoom')
 draw();drawMap(by('Map'),p)
}
function apply(i){
 pause();time=.8;p={...defaults,...presets[i][1]}
 ui.plane=i===8||i===6?'section':i===1||i===2?'core':'orbit'
 ui.force=i!==8;ui.zoom=1;by('Weight').checked=false;by('Preset').value=i
 refresh()
}
function edit(values){
 Object.assign(p,values);by('Preset').value='custom'
 if(!fit(p).valid){pause();ui.force=false}
 refresh()
}
let spin=false
function animate(ts){
 const dt=then?Math.min(.07,(ts-then)/1000):0;then=ts
 if(spin)ui.az+=dt*.42
 if(live)time=(time+dt*.19)%.8
 draw()
 if(live||spin)frame=requestAnimationFrame(animate)
}
function playback(){
 cancelAnimationFrame(frame);then=0
 set('Play',live?'Ⅱ Pause':'▶ Trace');set('Orbit',spin?'Stop spin':'Spin')
 if(live||spin)frame=requestAnimationFrame(animate)
}
export function pause(){live=spin=false;if(by('Play'))playback()}
function grid(e){
 const canvas=by('Map'),b=mapBox(canvas.clientWidth,canvas.clientHeight)
 const u=Math.round(96*(e.offsetX-b.x)/b.W)/96,v=Math.round(72*(1-(e.offsetY-b.y)/b.H))/72
 if(u<0||v<0||u>1||v>1)return
 return atGrid({...p,tilt:0},u,v)
}
function bind(){
 by('Instrength').max=1000;by('Instrength').step=1
 for(const [k] of params)by('In'+k).oninput=e=>{
  let v=+e.target.value
  if(k==='strength'&&v)v=range.minS*Math.pow(1000,(v-1)/999)
  if(k==='r'||k==='b')ui.force=true
  edit({[k]:v})
 }
 by('Policy').onchange=by('Steps').oninput=feedback
 by('Preset').onchange=e=>apply(+e.target.value)
 by('Reset').onclick=()=>{ui.az=.68;ui.el=.29;ui.sphere=ui.shell=true;by('Steps').value=12;by('Policy').value='sign';apply(0)}
 for(const [name,x] of [['Oppose',.1],['Flip',null],['Zero',0]])by(name).onclick=()=>{
  pause();time=.8;ui.force=true;edit({tilt:x??-p.tilt})
 }
 by('Tune').onclick=()=>{ui.force=true;edit({strength:stability(p).equal,tilt:0})}
 for(const [k,v] of [['Sphere','sphere'],['Shell','shell'],['Force','force']])by(k).onchange=e=>{
   ui[v]=e.target.checked
   if(v==='force'&&!ui.force){live=false;playback()}
   refresh()
 }
 for(const b of all('[data-plane]'))b.onclick=()=>{ui.plane=b.dataset.plane;spin=false;playback();refresh()}
 by('Camera').onclick=()=>{ui.az=.68;ui.el=.29;ui.zoom=1;spin=false;playback();draw()}
 by('Play').onclick=()=>{live=!live;if(live&&time>=.8)time=0;playback()}
 by('Time').oninput=e=>{live=false;time=+e.target.value/1000;playback();draw()}
 by('Orbit').onclick=()=>{ui.plane='orbit';spin=!spin;playback();refresh()}
 const c=by('Drawing')
 c.onpointerdown=e=>{if(ui.plane==='orbit'){c.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY];spin=false;playback()}}
 c.onpointermove=e=>{
  if(!drag)return
  ui.az+=(e.clientX-drag[0])*.01;ui.el=Math.max(-1.57,Math.min(1.57,ui.el+(e.clientY-drag[1])*.01))
  drag=[e.clientX,e.clientY];draw()
 }
 c.onlostpointercapture=c.onpointercancel=c.onpointerup=()=>{drag=null}
 c.onwheel=e=>{if(ui.plane==='orbit'){e.preventDefault();ui.zoom=Math.min(4,Math.max(.55,ui.zoom*Math.exp(-.001*e.deltaY)));draw()}}
 by('Map').onclick=e=>{const q=grid(e);if(q){ui.force=true;edit(q)}}
 by('Map').onpointermove=e=>{
   const q=grid(e)
   if(q)set('MapNote','r '+fmt(q.r)+' · s '+fmt(q.strength,6)+' · '+(fit(q).valid?labels[stability(q).state]:'Invalid'))
 }
 by('Map').onpointerleave=()=>set('MapNote','Pick a cell · waist radius →   log strength ↑')
 by('Export').onclick=()=>{
   const data=['r,strength,R,a,H,b,q,g,tilt,radial,axial,local,geometry_fits,waist_margin,sphere_margin']
   for(let i=0;i<=96;i++)for(let j=0;j<=72;j++){
    const q=atGrid({...p,tilt:0},i/96,j/72),s=stability(q),f=fit(q)
    data.push([q.r,q.strength,q.R,q.a,q.H,q.b,q.q,q.g,0,s.radial,s.axial,f.valid?s.state:'invalid',f.fits,f.valid?f.waistMargin:'',f.sphereMargin].join(','))
   }
   const a=document.createElement('a'),url=URL.createObjectURL(new Blob([data.join('\n')+'\n'],{type:'text/csv'}))
   a.href=url;a.download='torus-focus-equal-ends.csv';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000)
 }
 const jump=i=>{cursor=i;refresh()}
 by('Frame').oninput=e=>jump(+e.target.value)
 by('Match').onclick=()=>jump(554)
 by('Peak').onclick=()=>jump(summary.peakShare.index)
 by('Split').onclick=()=>jump(summary.peakImbalance.index)
 by('Weight').onchange=refresh
 new ResizeObserver(()=>{if(!root.hidden){draw();drawMap(by('Map'),p)}}).observe(root)
}
export function open(input){
 mesh=input.mesh;run=input.run;source=input.shown
 if(!by('Drawing')){markup();bind()}
 if(lastRun!==run){summary=run?.series?scan(run.series):null;lastRun=run}
 cursor=run?Math.max(0,Math.min(input.index||0,run.series.t.length-1)):0
 refresh()
}
