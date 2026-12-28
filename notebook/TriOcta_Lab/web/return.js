import {defaults,simulate,ledger,label,dist,az} from './return-flow.js'
import {gateStats,gatePair} from './return-gates.js'
import {scene,timing,stackScene,layerMax,layerBounds,layerSpan,makeLayer,newStack,readStack,gridDefault,makeGrid,inPlane} from './return-draw.js'
import {createImpacts} from './return-draw.js'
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
// Stack editor. Placement belongs only to this read-only rendering mode.
// Reuse the served return assets so existing Lab sessions can refresh in place.
const legacyKey='triocta.return.stack.v1',stackKey='triocta.return.stack.v2'
const originalKey='triocta.return.stack.beforeGrid'
let original=''
const stackCamera=()=>({az:-.48,el:.30,zoom:1,panX:0,panY:0,lock:null,
 focus:true,hands:true,routes:true,labels:false,tags:true,axis:true,group:true,plane:null})
let stacked=false,layout=newStack(),view=stackCamera(),frame,tool='orbit',lastLayout=''
const past=[],future=[]
const picked=()=>layout.layers.find(l=>l.id===layout.active)
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x))
const editField=(k,label,unit='',range)=>{
 const [a,b,step]=layerBounds[k], [lo,hi]=range||[a,b]
 return '<div class="trsField"><label for="trVal_'+k+'">'+label+'</label>'+
 '<input type="number" id="trVal_'+k+'" min="'+a+'" max="'+b+'" step="'+step+'" data-place="'+k+'"><span>'+unit+'</span>'+
 '<input type="range" aria-label="'+label+'" min="'+lo+'" max="'+hi+'" step="'+step+'" id="trSlide_'+k+'" data-place="'+k+'"></div>'
}
const editorSidebar=()=>`
 <aside class="panel trCard trsLayers">
  <div class="trFlex trBetween"><h2>Grid</h2><span id="trCells" class="trDim"></span></div>
  <div class="trsPresets trsBuild">
   <button id="trCube" title="27 torus and kernel pairs in three directions">3 × 3 × 3</button>
   <button id="trSix" title="Two columns of three pairs in side view">2 × 1 × 3</button>
  </div>
  <button id="trOverlap" title="Make a 3 × 3 × 3 lattice with overlapping torus tubes on all axes">Overlap XYZ</button>
  <div class="trsDials">
   <label>X<input id="trNx" type="number" value="3" min="1" max="27" step="1"></label>
   <label>Y<input id="trNy" type="number" value="3" min="1" max="27" step="1"></label>
   <label>Z<input id="trNz" type="number" value="3" min="1" max="27" step="1"></label>
  </div>
  <div class="trsDials trsPitches">
   <label>XY spacing<input id="trPitch" type="number" value="2.14" min=".01" max="8" step=".01"></label>
   <label>Z spacing<input id="trRise" type="number" value="1.11" min=".01" max="8" step=".01"></label>
  </div>
  <button id="trBuild">Apply grid</button>
  <p id="trEdStatus" role="status" aria-live="polite"></p>
  <button id="trOriginal" hidden>Restore draft</button>
  <div class="trsDivider"></div>
  <div class="trFlex trBetween"><h2>Layers</h2><span id="trLayerCount" class="trDim"></span></div>
  <div class="trsPair">
   <select id="trNewKind" aria-label="New layer type">
    <option value="pair">Torus + kernel</option><option value="torus">Torus only</option><option value="kernel">Kernel only</option>
   </select>
   <select id="trPlace" aria-label="Place new layer"><option value="over">Above</option><option value="under">Below</option><option value="here">In place</option></select>
  </div>
  <button id="trAdd">＋ Add layer</button>
  <div id="trLayerList" aria-label="Stack layers"></div>
  <div class="trFlex trsOrder">
   <button id="trUp" aria-label="Move layer up" title="Exchange height with the layer above">↑</button>
   <button id="trDown" aria-label="Move layer down" title="Exchange height with the layer below">↓</button>
   <button id="trCopy">Duplicate</button>
   <button id="trDelete" aria-label="Remove selected layer" title="Remove selected layer">Remove</button>
  </div>
  <h3>Vertical spacing</h3>
  <div class="trsSpacing">
   <label for="trSpace">Gap</label><input type="number" id="trSpace" min="-4" max="4" step=".01" value="0.08">
   <button id="trSpaceAll" title="Arrange all layers on the Z axis, with this gap between their height bounds">Stack all</button>
  </div>
  <p id="trSpan"></p>
  <h3>Try a layout</h3>
  <div class="trsPresets"><button data-trpreset="tower">Tower</button><button data-trpreset="nested">Nested</button>
   <button data-trpreset="cross">Crossed</button><button data-trpreset="opposed">Opposed spin</button></div>
 </aside>`
const editorFields=()=>`
 <aside class="panel trCard trsEditor">
  <div class="trFlex trBetween"><h2 id="trLayerTitle">Layer</h2><button id="trRestore">Reset layer</button></div>
  <div class="trFlex trsName"><input id="trLayerColor" type="color" aria-label="Layer color"><input id="trLayerName" maxlength="32" aria-label="Layer name" autocomplete="off"></div>
  <div class="trsKinds"><label><input type="checkbox" id="trTorus">Outer torus</label><label><input type="checkbox" id="trKernel">Tri-Octagon</label></div>
  <h3>Placement</h3>
  ${editField('z','Z height','',[-4,4])}${editField('scale','Scale','×')}${editField('turn','Turn','°')}${editField('tilt','Tilt','°')}
  <details id="trMore"><summary>More axes &amp; offsets</summary>
  ${editField('roll','Roll','°')}${editField('x','X shift','',[-4,4])}${editField('y','Y shift','',[-4,4])}
  </details>
  <h3>Motion &amp; visibility</h3>
  ${editField('spin','Spin','×')}${editField('offset','Tick shift','',[-120,120])}${editField('opacity','Opacity','')}
  <p id="trLayerNow"></p>
  <div class="trsDivider"></div>
  <h2>Seed collisions</h2>
  <div class="trsDials trsPitches">
   <label title="World units, measured in outer panel widths">Seed radius<input id="trSeedRadius" type="number" value="0.10" min="0.01" max="0.25" step="0.01"></label>
   <label title="Normal restitution from 0 to 1">Bounce<input id="trBounce" type="number" min="0" max="1" value="0.90" step="0.05"></label>
  </div>
  <p id="trImpactDetail"></p>
  <p>Seeds from different tori can deflect in 3D, then return to their original paths. The replay ledger stays fixed.</p>
 </aside>`
const editorTools=()=>`
 <div class="trFlex trsFiles">
  <button id="trUndo">Undo</button><button id="trRedo">Redo</button>
  <button id="trSave">Save stack ↓</button><button id="trOpen">Open stack</button>
  <input type="file" hidden id="trFile" accept=".json,application/json">
  <button id="trClear">Reset stack</button>
 </div>`
const editorCamera=()=>`
 <div class="trFlex trsCamera">
  <button id="trFit">Fit</button><button id="trOutZoom" aria-label="Zoom out">−</button><button id="trInZoom" aria-label="Zoom in">＋</button>
  <div class="trFlex trsTools"><button data-trtool="orbit">Orbit</button><button data-trtool="move">Move</button><button data-trtool="pan">Pan</button></div>
 </div>`
const editorChecks=()=>`
 <div class="trFlex trChecks trsChecks">
  ${[['hands','Phase hands'],['focus','Rings'],['routes','Flights'],['labels','Gaps'],['tags','Layer IDs'],['axis','Z axis']].map(([k,title])=>'<label><input type="checkbox" data-stackcam="'+k+'">'+title+'</label>').join('')}
  <span class="trDim" id="trToolHint"></span>
 </div>`
const editorHelp=()=>`
 <details class="panel trCard trsHelp">
  <summary>How stacking works</summary>
  <p>The grid buttons make centered pairs from scratch. X, Y and Z are counts. XY and Z spacing measure center to center, in outer panel widths. Apply spacing realigns an existing grid and keeps individual colors, tilts and spin. Changing the counts starts a new grid. Restore draft returns to the protected pre-grid copy.</p>
  <p>In Side or Axial view, identical layers behind each other are drawn once. The selected layer takes priority. Orbit to separate them or use Slice to inspect a single plane. These controls never delete layers. Choose All layers to see the entire stack again.</p>
  <p>Choose a torus, the nested Tri-Octagon kernel or both. Add it above, below or at the selected center. Above and Below skip occupied heights at the same X and Y when Gap is nonnegative. Duplicate copies the selected display settings. Click a number on the canvas to select that layer. Drag in Move mode to slide it parallel to the screen. Side view lets you adjust height. Use Axial to position X and Y. Wheel to zoom. Pan shifts the whole view.</p>
  <p>All distances are in outer panel widths. Scale applies uniformly to the selected layer. Roll about X, tilt about Y and turn about Z are applied in that order. Spin adds signed turns per replay revolution. A positive tick shift shows a later point in the same run, held at the ends of the recording. The thin clock hands show the recorded phases on the three outer panels. Kernel-only layers also show the phases on the inner panels. Display rotation is separate from phase.</p>
  <p>The arrows swap heights. Stack all centers every layer on the Z axis in list order, including hidden layers. Gap is the space between the vertical limits of the meshes. A negative gap allows overlap. The Collisions option adds guided rebounds between visible tori. Slice and camera changes only affect the view. A gold ring marks contact. Uncheck Collisions to compare against the recorded flight guides. Each copy uses the same recorded run and flight rules. Placement does not change the ledger or feed back into the kernel.</p>
  <p>Save stack exports placement settings only. Open stack applies them to this replay. A local draft stays in this browser at this Lab address when storage is available.</p>
 </details>`

function markup(){
 root.innerHTML=`
 <div class="trHeader"><div><h1 id="trTitle">Torus return</h1><p><span id="trRun"></span><span class="trsNote"> · Shared across layers</span></p></div>
 <div class="trFlex"><button id="trStack">Stack layers</button>${editorTools()}<button id="trSource">Use seed 24</button><button id="trLive">Current run</button><button id="trCSV">Export ledger ↓</button><button id="trReset">Reset</button></div></div>
 <div class="trModes">${modes.map(([m,title])=>'<button data-trmode="'+m+'">'+title+'</button>').join('')}<p id="trExplain"></p></div>
 <section class="trGrid">
  ${editorSidebar()}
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
    <div class="trFlex trPad"><div class="trFlex"><button id="trOrbit">Oblique</button><button id="trTop">Axial</button><button id="trSide">Side</button></div>${editorCamera()}<span class="trDim" id="trNow"></span></div>
    <div class="trFlex trsPlane">
     <label>Slice <select id="trPlane"><option value="">All layers</option></select></label>
     <label><input type="checkbox" data-stackcam="group">Group depth copies</label>
     <label><input id="trImpacts" type="checkbox" checked>Collisions</label>
     <button id="trNextHit">Next collision</button>
     <span id="trHitReport"></span>
     <span class="trDim" id="trShowing"></span>
    </div>
    <div class="trStage"><canvas id="trScene" aria-label="Six triangular ports on the shell, two end rings, a waist and the torus carrying packets"></canvas><div id="trEvent"></div></div>
    <div class="trFlex trChecks trStandardChecks">${[['shell','Torus'],['mesh','Panels'],['focus','Rings'],['routes','Paths'],['labels','Labels']].map(([a,b])=>'<label><input data-trcam="'+a+'" type="checkbox" checked>'+b+'</label>').join('')}<span class="trDim">Drag to orbit</span></div>
    ${editorChecks()}
    <div class="trFlex trPlayer"><button id="trPlay">▶ Play</button><button id="trMinus" aria-label="Previous tick">‹</button><input id="trSeek" type="range" step="1" min="0" aria-label="Replay tick"><button id="trPlus" aria-label="Next tick">›</button>
     <select id="trSpeed" aria-label="Playback speed"><option value="1">1 / s</option><option value="4" selected>4 / s</option><option value="15">15 / s</option><option value="60">60 / s</option></select></div>
   </div>
   ${editorHelp()}
   <div class="panel trTime">
    <div class="trFlex trBetween"><h2>Contact history</h2><div class="trFlex"><button id="trJump">Next return</button><button id="trFlip">Next flip</button></div></div>
    <canvas id="trTrack" aria-label="Timeline of windows, launches, arrivals and pole reversals"></canvas>
    <p><span class="trUp">● Upper</span> &nbsp; <span class="trDn">● Lower</span> &nbsp; <span class="trGood">● Accepted</span> &nbsp; <span class="trHot">● Rejected / flip</span> &nbsp; ● Blocked or unreadable</p>
   </div>
  </div>
  ${editorFields()}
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
function keepOriginal(){
 if(!original)original=lastLayout
 try{if(!localStorage.getItem(originalKey))localStorage.setItem(originalKey,original)}catch{}
}
function describeGrid(){
 const g=layout.grid
 const active=picked()
 if(view.plane&&!inPlane(active,view.plane)){view.plane=null;fit()}
 if(g){
   for(const [field,key] of [['Nx','nx'],['Ny','ny'],['Nz','nz'],['Pitch','xy'],['Rise','dz']])
      el(field).value=g[key]
 }
 describeSize()
 el('Original').hidden=!original
 if(original)write('Original','Restore draft · '+layoutCount(readStack(original)))
 const o=el('Plane')
 o.replaceChildren(new Option('All layers',''))
 for(const axis of ['z','y','x']){
    const values=[...new Set(layout.layers.map(l=>l[axis]))].sort((a,b)=>a-b)
    if(values.length<2)continue
    for(const value of values){
      const label=axis.toUpperCase()+' = '+value
      const option=new Option(label,axis+':'+value)
      option.selected=view.plane?.axis===axis&&view.plane.value===value
      o.add(option)
    }
 }
}
function describeSize(){
 const [x,y,z]=['Nx','Ny','Nz'].map(k=>el(k).valueAsNumber)
 const n=x*y*z,valid=[x,y,z].every(j=>Number.isInteger(j)&&j>0)&&n<=layerMax
 const g=layout.grid
 write('Cells',valid?n+' cells':'Max '+layerMax)
 el('Build').disabled=!valid
 write('Build',g&&x===g.nx&&y===g.ny&&z===g.nz?'Apply spacing':'Build grid')
}
function applyGrid(spec,fresh){
 let next
 try{next=makeGrid(spec,fresh?null:layout)}
 catch(error){write('EdStatus',error.message);return}
 keepOriginal()
 view.plane=null
 if(fresh||!layout.grid){
   view=stackCamera();view.az=0;view.el=0;switchTool('orbit')
 }
 edit(()=>{layout=next},'Grid centered. Undo restores the prior layout.')
}
function bindGrid(){
 el('Overlap').onclick=()=>{
   el('Impacts').checked=true
   applyGrid({...gridDefault,dz:.73},true)
   write('EdStatus','Overlap on all axes. Try Next collision.')
 }
 el('Cube').onclick=()=>applyGrid(gridDefault,true)
 el('Six').onclick=()=>applyGrid({...gridDefault,nx:2,ny:1},true)
 el('Build').onclick=()=>applyGrid({
    nx:el('Nx').valueAsNumber,ny:el('Ny').valueAsNumber,nz:el('Nz').valueAsNumber,
    xy:el('Pitch').valueAsNumber,dz:el('Rise').valueAsNumber
 },false)
 for(const id of ['Nx','Ny','Nz'])el(id).oninput=describeSize
 el('Original').onclick=()=>{
   if(!original)return
   view=stackCamera();view.az=view.el=0
   edit(()=>{layout=readStack(original)},'Original draft restored.')
 }
 el('Plane').onchange=e=>{
    const [axis,n]=e.target.value.split(':')
    view.plane=axis?{axis,value:Number(n)}:null
    if(axis){
       view.az=axis==='x'?-Math.PI/2:0;view.el=axis==='z'?Math.PI/2:0
       if(!inPlane(picked(),view.plane)){
          const matches=layout.layers.filter(l=>inPlane(l,view.plane))
          layout.active=(matches.find(l=>l.visible)||matches[0]).id
       }
    }
    fit();refreshStack();reveal();remember()
 }
}
function refreshList(){
 const {layers,active}=layout,idx=layers.findIndex(l=>l.id===active)
 const list=el('LayerList')
 const oldTop=list.scrollTop
 list.replaceChildren()
 for(const l of layers){
   const row=document.createElement('div'),pick=document.createElement('button'),eye=document.createElement('button')
   row.className='trsLayer'+(l.id===active?' isActive':'')+(!l.visible?' isHidden':'')
   row.style.setProperty('--mark',l.color)
   const number=document.createElement('b'),col=document.createElement('span'),info=document.createElement('small')
   number.textContent=l.id
   col.textContent=l.name
   info.textContent=layout.grid?('Z '+l.z+' · Y '+l.y):(l.kernel?(l.torus?'Pair':'Kernel'):'Torus')+' · Z '+fmt(l.z,2)
   col.append(info);pick.append(number,col)
   pick.title=l.name+' · X '+l.x+' · Y '+l.y+' · Z '+l.z+' · '+fmt(l.scale,2)+'×'
   pick.setAttribute('aria-pressed',String(active===l.id))
   pick.onclick=()=>{choose(l.id);el('LayerList').querySelector('.isActive button').focus({preventScroll:true})}
   eye.textContent=l.visible?'◉':'○'
   const desc=(l.visible?'Hide ':'Show ')+l.name
   eye.title=desc;eye.setAttribute('aria-label',desc)
   eye.onclick=()=>edit(()=>{l.visible=!l.visible},l.visible?'Layer hidden.':'Layer shown.')
   row.append(pick,eye);list.append(row)
 }
 list.scrollTop=oldTop
 el('Delete').disabled=layers.length===1
 el('Down').disabled=idx===layers.length-1
 el('Up').disabled=idx===0
 el('Add').disabled=el('Copy').disabled=layers.length===layerMax
 write('LayerCount',layers.length+' / '+layerMax)
}
function showFields(except){
 const l=picked()
 if(except!==el('LayerName'))el('LayerName').value=l.name
 if(except!==el('LayerColor'))el('LayerColor').value=l.color
 write('LayerTitle','Layer '+l.id)
 el('Torus').checked=l.torus;el('Kernel').checked=l.kernel
 for(const k of Object.keys(layerBounds)){
   const slider=el('Slide_'+k),box=el('Val_'+k)
   const wide=['x','y','z','offset'].includes(k)
   if(wide&&except!==slider){
     const n=Math.max(k==='offset'?120:4,Math.ceil(Math.abs(l[k])))
     slider.min=-n;slider.max=n
   }
   if(except!==slider)slider.value=l[k]
   if(except!==box)box.value=l[k]
 }
 const bounds=layerSpan(l,input.mesh)
 write('Span','Selected Z range  '+fmt(bounds[0]+l.z,2)+' to '+fmt(bounds[1]+l.z,2))
}
function switchTool(mode){
 tool=mode
 any('[data-trtool]').forEach(b=>{
   const on=b.dataset.trtool===tool
   b.classList.toggle('selected',on);b.setAttribute('aria-pressed',String(on))
 })
 write('ToolHint',mode==='orbit'?'Drag to orbit · Wheel to zoom':mode==='pan'?'Drag to pan':'Drag to move selected layer')
 el('Scene').style.cursor=stacked&&tool==='move'?'move':''
}
function fit(){
 view.zoom=1;view.panX=view.panY=0;view.lock=null
}
function refreshStack(msg=''){
 el('Undo').disabled=!past.length
 el('Redo').disabled=!future.length
 describeGrid();refreshList();showFields()
 write('EdStatus',msg)
 any('[data-stackcam]').forEach(b=>b.checked=view[b.dataset.stackcam])
 paint()
}
function reveal(){
 const list=el('LayerList'),row=list.querySelector('.isActive')
 if(row.offsetTop<list.scrollTop)list.scrollTop=row.offsetTop
 if(row.offsetTop+row.offsetHeight>list.scrollTop+list.clientHeight)
  list.scrollTop=row.offsetTop+row.offsetHeight-list.clientHeight
}
function remember(){
 lastLayout=JSON.stringify(layout)
 try{localStorage.setItem(stackKey,lastLayout)}
 catch{write('EdStatus','Use Save stack to keep this layout. Browser storage is unavailable.')}
}
function choose(id){
 if(layout.active!==id){layout.active=id;remember();refreshStack();reveal()}
}
function commit(msg='',refit=true){
 const next=JSON.stringify(layout)
 if(next!==lastLayout){
   past.push(lastLayout);if(past.length>60)past.shift()
   future.length=0
 }
 if(refit)fit()
 refreshStack(msg);remember();reveal()
}
function undo(source,dest){
 if(!source.length)return
 dest.push(lastLayout);layout=readStack(source.pop())
 fit();refreshStack();remember();reveal()
}
function edit(fn,msg,refit){
 fn()
 commit(msg,refit)
}
function placeNumber(key,n){
 const [lo,hi,step]=layerBounds[key]
 return +clamp(n,lo,hi).toFixed(step===1?0:2)
}
function sortLayers(){
 layout.layers.sort((a,b)=>b.z-a.z)
}
function gap(){
 const a=el('Space')
 a.value=+clamp(Number.isFinite(a.valueAsNumber)?a.valueAsNumber:.08,-4,4).toFixed(2)
 return Number(a.value)
}
function addLayer(clone){
 if(layout.layers.length>=layerMax)return
 const l=picked(),side=el('Place').value,kind=el('NewKind').value
 const {layers}=layout
 let id=1
 while(layers.some(x=>x.id===id))id++
 const next=makeLayer(id),i=layers.indexOf(l)
 const item=clone?{...l,id,visible:true,name:next.name,color:next.color}:
   {...next,torus:kind!=='kernel',kernel:kind!=='torus',x:l.x,y:l.y}
 const [lo,hi]=layerSpan(l,input.mesh),[a,b]=layerSpan(item,input.mesh)
 const space=gap(),above=side==='over'
 let z=l.z+(above?hi-a+space:side==='under'?lo-b-space:0)
 // A new layer requested in the middle of a stack skips occupied slots.
 // A negative gap or "In place" deliberately allows overlap.
 if(side!=='here'&&space>=0){
   const neighbors=layers.filter(q=>q!==l&&q.x===l.x&&q.y===l.y&&(above?q.z>=l.z:q.z<=l.z))
   if(above)neighbors.reverse()
   for(const q of neighbors){
     const [low,high]=layerSpan(q,input.mesh)
     if(z+b>q.z+low-space+.005&&z+a<q.z+high-.005+space)
       z=above?q.z+high+space-a:q.z+low-space-b
   }
 }
 if(Math.abs(z)>100)return write('EdStatus','Height exceeds ±100. Adjust the gap, scale or placement.')
 item.z=placeNumber('z',z)
 edit(()=>{
    delete layout.grid
    layers.splice(i+(side==='under'?1:0),0,item)
    layout.active=id
    sortLayers()
 },'Added '+item.name+' at Z '+fmt(item.z)+'.')
}
function reorder(move){
 const l=picked(),a=layout.layers,i=a.indexOf(l),j=i+move,target=a[j]
 if(!target)return
 edit(()=>{
   const prev=l.z
   l.z=target.z;target.z=prev
   a[i]=target;a[j]=l
 },'Layer heights exchanged.')
}
function spaceAll(){
 const step=gap(),layers=layout.layers
 const spans=layers.map(l=>layerSpan(l,input.mesh))
 const total=spans.reduce((sum,[lo,hi])=>sum+hi-lo,0)+(layers.length-1)*step
 let z=total/2
 const centers=spans.map(([lo,hi])=>{
   const value=+(z-hi).toFixed(2);z-=hi-lo+step;return value
 })
 if(centers.some(z=>Math.abs(z)>100))return write('EdStatus','The stack exceeds ±100. Reduce the scale or gap.')
 edit(()=>{
   delete layout.grid
   layers.forEach((l,i)=>{l.x=l.y=0;l.z=centers[i]})
   sortLayers()
 },'Centered on Z · gap '+fmt(step)+'.')
}
function preset(name){
 keepOriginal();view.plane=null
 const layer=makeLayer
 const sets={
   tower:[layer(3,{z:1.08,turn:60}),layer(2,{turn:30}),layer(1,{z:-1.08})],
   nested:[layer(3,{scale:.54,turn:-30}),layer(2,{scale:.80,turn:30}),layer(1,{scale:1.4,kernel:false})],
   cross:[layer(3,{scale:.78,tilt:90,kernel:false}),layer(2,{scale:.78,roll:90,kernel:false}),layer(1)],
   opposed:[layer(2,{z:.54,turn:30,spin:.25}),layer(1,{z:-.54,spin:-.25})]
 }
 edit(()=>{layout={version:1,active:2,layers:sets[name]}},name==='opposed'?'Press Play to see the two directions.':'Layout applied. Undo restores your stack.')
}
function setStack(on){
 stacked=on
 root.classList.toggle('trStacked',on)
 el('Stack').setAttribute('aria-pressed',String(on))
 write('Stack',on?'← Torus return':'Stack layers')
 write('Title',on?'Layer stack':'Torus return')
 root.setAttribute('aria-label',on?'Layer stack':'Torus return')
 el('Scene').setAttribute('aria-label',on?'Stacked outer tori and nested Tri-Octagon clocks. Drag to orbit the view.':
  'Six triangular ports on the shell, two end rings, a waist and the torus carrying packets')
 switchTool(tool)
 if(on){refreshStack();reveal()}else paint()
}
let impactModel,impactRun,impactKey='',impactFrame=0,impactBusy=false,searchVersion=0
function bindImpacts(){
 for(const [name,low,high,fallback] of [['SeedRadius',.01,.25,.1],['Bounce',0,1,.90]]){
   el(name).onchange=e=>{
      const a=e.target
      a.value=clamp(Number.isFinite(a.valueAsNumber)?a.valueAsNumber:fallback,low,high).toFixed(2)
      paint()
   }
 }
 el('Impacts').onchange=()=>{
    if(el('Impacts').checked)enableFlights()
    paint()
 }
 el('NextHit').onclick=nextImpact
}
function enableFlights(){
 view.routes=true
 root.querySelector('[data-stackcam="routes"]').checked=true
}
function impactSettings(){
 const radius=clamp(el('SeedRadius').valueAsNumber||.10,.01,.25)
 const val=el('Bounce').valueAsNumber
 const bounce=clamp(Number.isFinite(val)?val:.9,0,1)
 const key=JSON.stringify([radius,bounce,layout.layers.map(l=>
    [l.id,l.x,l.y,l.z,l.turn,l.tilt,l.roll,l.scale,l.offset,l.spin,l.visible,l.torus])])
 if(s!==impactRun||key!==impactKey){
    impactRun=s;impactKey=key
    impactModel=createImpacts(s,layout.layers,{radius,bounce})
 }
 return impactModel
}
function setHitText(str,hot=false){
 write('HitReport',str);el('HitReport').classList.toggle('trImpactHot',hot)
}
function nextImpact(){
 if(!s||impactBusy)return
 pause();enableFlights();el('Impacts').checked=true
 const model=impactSettings(),request=++searchVersion
 let start=pos,limit=Math.min(rangeMax,start+120)
 const selected=new Set(layout.layers.filter(x=>inPlane(x,view.plane)).map(x=>x.id))
 function chunk(){
    if(!stacked||request!==searchVersion||root.hidden)return
    const next=Math.min(start+2,limit)
    const h=model.next(start,next-start)
    if(h&&h.ids.some(x=>selected.has(x))){
       // Include contacts created right at a new launch boundary.
       go(h.time+1e-8)
       return
    }
    start=h?h.time:next
    if(start<limit-1e-9){
       setHitText('Looking ahead · '+Math.floor(start))
       requestAnimationFrame(chunk)
    }else{
       setHitText('No hits through tick '+Math.floor(limit))
       write('ImpactDetail','Try closer spacing, a larger radius or a different plane.')
    }
 }
 requestAnimationFrame(chunk)
}
function impactsAt(){
 cancelAnimationFrame(impactFrame)
 searchVersion++;impactBusy=false
 const enabled=el('Impacts').checked
 const ready=layout.layers.filter(l=>l.visible&&l.torus).length>=2
 el('NextHit').disabled=!ready
 if(!enabled||!ready||!view.routes){
    setHitText(!enabled?'Original flights':!view.routes?'Flights hidden':'Add a second torus')
    write('ImpactDetail','')
    return null
 }
 const model=impactSettings()
 if(!model.seek(pos,12)){
    impactBusy=true
    setHitText('Tracking · '+Math.floor(model.tick)+' / '+Math.floor(pos))
    el('NextHit').disabled=true
    write('ImpactDetail','Calculating paths from earlier launches…')
    if(!playing)impactFrame=requestAnimationFrame(paint)
    return null
 }
 const obs=model.at(pos)
 const visible=new Set(layout.layers.filter(x=>inPlane(x,view.plane)).map(x=>x.id))
 const recent=obs.events.filter(h=>h.ids.some(x=>visible.has(x)))
 const ids=new Set(frame?.targets.map(x=>x.id))
 const h=recent.findLast(hit=>hit.ids.includes(layout.active)&&hit.ids.every(i=>ids.has(i)))||
     recent.findLast(hit=>hit.ids.every(i=>ids.has(i)))||recent.at(-1)
 setHitText(count(obs.count)+' hits'+(h?' · '+h.ids.join(' ↔ '):' · all layers'),!!h)
 const details=h?'Tick '+fmt(h.time,3)+' · layers '+h.ids.join(' and ')+' · launches '+h.starts.join(' and ')+'.':
      'Gold rings mark contact. Hollow dots show the original route.'
 write('ImpactDetail',details+(obs.skipped?' '+obs.skipped+' simultaneous candidates deferred.':''))
 return obs
}
function initStack(){
 bindImpacts()
 // The previous editor's draft remains untouched even if this page is reloaded.
 function stored(key){
    try{const raw=localStorage.getItem(key);return raw?readStack(raw):null}catch{return null}
 }
 const legacy=stored(legacyKey),saved=stored(stackKey),prior=stored(originalKey)||legacy
 if(prior)original=JSON.stringify(prior)
 if(saved||legacy)layout=saved||legacy
 if(layout.grid||layout.layers.length===6)view.az=view.el=0
 bindGrid()
 lastLayout=JSON.stringify(layout)
 el('Stack').onclick=()=>{
   setStack(!stacked)
   history.replaceState(null,'',stacked?'#stack':'#return')
 }
 for(const key of ['Torus','Kernel'])el(key).onchange=e=>edit(()=>{
    const l=picked()
    l[key.toLowerCase()]=e.target.checked
    if(!l.torus&&!l.kernel)l[key==='Torus'?'kernel':'torus']=true
 })
 el('Undo').onclick=()=>undo(past,future)
 el('Redo').onclick=()=>undo(future,past)
 el('Add').onclick=()=>addLayer(false)
 el('Copy').onclick=()=>addLayer(true)
 el('Up').onclick=()=>reorder(-1)
 el('Down').onclick=()=>reorder(1)
 el('SpaceAll').onclick=spaceAll
 el('Delete').onclick=()=>edit(()=>{
   const rows=layout.layers,i=rows.indexOf(picked())
   delete layout.grid
   rows.splice(i,1);layout.active=rows[Math.min(rows.length-1,i)].id
 },'Layer removed. Undo brings it back.')
 el('Restore').onclick=()=>edit(()=>{
    const l=picked()
    Object.assign(l,makeLayer(l.id,{name:l.name,z:l.z,torus:l.torus,kernel:l.kernel}))
 },'Layer settings reset at the same height.')
 el('Clear').onclick=()=>edit(()=>{keepOriginal();layout=newStack();view=stackCamera();switchTool('orbit');el('Space').value=.08},'Starting layout restored.')
 el('LayerName').onchange=e=>edit(()=>{picked().name=e.target.value.trim().slice(0,32)||picked().name},'',false)
 el('LayerColor').oninput=e=>{picked().color=e.target.value;paint()}
 el('LayerColor').onchange=()=>commit('',false)
 for(const b of any('[data-place]')){
   const key=b.dataset.place
   b.oninput=()=>{
     if(!Number.isFinite(b.valueAsNumber))return
     const l=picked()
     l[key]=placeNumber(key,b.valueAsNumber)
     showFields(b)
     if(['x','y','z','scale','tilt','roll','turn'].includes(key))fit()
     paint()
   }
   b.onchange=()=>{if(key==='z')sortLayers();commit('',false)}
 }
 any('[data-trpreset]').forEach(b=>b.onclick=()=>preset(b.dataset.trpreset))
 any('[data-trtool]').forEach(b=>b.onclick=()=>switchTool(b.dataset.trtool))
 any('[data-stackcam]').forEach(b=>b.onchange=()=>{view[b.dataset.stackcam]=b.checked;paint()})
 el('Fit').onclick=()=>{fit();paint()}
 for(const [name,factor] of [['InZoom',1.25],['OutZoom',.8]])el(name).onclick=()=>{
    view.zoom=clamp(view.zoom*factor,.25,12);paint()
 }
 el('Save').onclick=()=>{
   const file=new Blob([JSON.stringify(layout,null,2)],{type:'application/json'})
   const url=URL.createObjectURL(file),a=document.createElement('a')
   a.href=url;a.download='TriOcta-stack.json';a.click()
   setTimeout(()=>URL.revokeObjectURL(url),2000)
 }
 el('Open').onclick=()=>el('File').click()
 el('File').onchange=async e=>{
   const file=e.target.files?.[0]
   e.target.value=''
   if(!file)return
   try{
     if(file.size>65536)throw Error('Choose a smaller stack file.')
     const parsed=readStack(await file.text())
     keepOriginal();view.plane=null
     edit(()=>{layout=parsed},'Loaded '+layoutCount(parsed)+'.')
   }catch(err){write('EdStatus',err instanceof SyntaxError?'Choose a valid JSON stack file.':err.message)}
 }
}
function layoutCount(value){return value.layers.length+(value.layers.length===1?' layer':' layers')}
function stackPointer(e){
 const x=e.offsetX,y=e.offsetY
 const hit=view.tags&&frame?.targets.findLast(q=>Math.hypot(q.x-x,q.y-y)<16)
 if(hit)choose(hit.id)
 const l=picked()
 return {stack:true,mode:e.shiftKey?'pan':tool,point:e,frame,layer:l,initial:[l.x,l.y,l.z]}
}
function stackMove(e){
 const {mode,point,frame:f,layer,initial}=drag
 const dx=e.clientX-point.clientX,dy=e.clientY-point.clientY
 if(mode==='move'&&f&&layer.visible){
    view.lock={cx:f.cx,cy:f.cy,k:f.k}
    for(const [i,k] of ['x','y','z'].entries()){
      layer[k]=placeNumber(k,initial[i]+(dx*f.right[i]-dy*f.up[i])/f.sz)
    }
    showFields()
    drag.moved=true
 }else if(mode==='pan'){
    view.panX+=dx;view.panY+=dy;drag.point=e
 }else{
    view.lock=null
    view.az+=dx*.009;view.el=clamp(view.el+dy*.009,-Math.PI/2,Math.PI/2)
    drag.point=e
 }
 paint()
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
 if(stacked){
    const overlay=impactsAt()
    frame=stackScene(el('Scene'),input.mesh,s,pos,view,layout,series,overlay)
    write('Showing',frame?(frame.sites<frame.visible?frame.visible+' layers · '+frame.sites+' views':frame.visible+' of '+layout.layers.length+' shown'):'All hidden')
    const item=picked(),tick=Math.floor(clamp(pos+item.offset,0,rangeMax))
    write('Now','Tick '+(overlay?fmt(pos,2):k)+' / '+rangeMax)
    write('LayerNow',(item.visible?'Tick '+tick:'Hidden')+' · '+fmt((item.turn+item.spin*(clamp(pos+item.offset,0,rangeMax)*360/p.period))%360,1)+'° · '+p.period+' ticks / turn')
    el('Seek').value=k
    return
 }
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
 if(last&&!(stacked&&impactBusy))pos=Math.min(rangeMax,pos+Math.min(.08,(ms-last)/1000)*+el('Speed').value)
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
 initStack()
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
 for(const [k,a,e] of [['Orbit',-.42,.51],['Top',0,Math.PI/2],['Side',0,0]])el(k).onclick=()=>{
  if(stacked){view.az=a;view.el=e;fit()}else{cam.az=a;cam.el=e;cam.zoom=1}
  paint()
 }
 any('[data-trcam]').forEach(b=>b.onchange=()=>{cam[b.dataset.trcam]=b.checked;paint()})
 el('trial').onchange=packets
 const c=el('Scene')
 c.onpointerdown=e=>{if(!e.isPrimary)return;drag=stacked?stackPointer(e):e;c.setPointerCapture(e.pointerId)}
 c.onpointermove=e=>{
  if(!drag||!e.isPrimary)return
  if(drag.stack)return stackMove(e)
  cam.az+=(e.clientX-drag.clientX)*.009;cam.el=Math.max(-1.571,Math.min(1.571,cam.el+(e.clientY-drag.clientY)*.009))
  drag=e;paint()
 }
 c.onpointerup=c.onpointercancel=c.onlostpointercapture=e=>{
  if(!e.isPrimary)return
  if(drag?.moved){sortLayers();commit('',false)}
  drag=null
 }
 c.onwheel=e=>{
  e.preventDefault()
  const a=Math.exp(-e.deltaY*.001)
  if(stacked)view.zoom=clamp(view.zoom*a,.25,12)
  else cam.zoom=clamp(cam.zoom*a,.5,2.4)
  paint()
 }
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
 const sameSource=input?.run?.series===arg.run?.series
 input=arg
 if(!el('Scene')){markup();bind();load()}
 setStack(location.hash==='#stack')
 el('Live').disabled=!arg.run?.series
 if(s&&sameSource)return
 if(arg.run?.series){++request;use(arg.run)}else seed()
}
