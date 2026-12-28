import {solids} from './solids-math.js'
import {placement,paint,icon,colors} from './solids-scene.js'
import {rad} from './cube-math.js'

const names={tetrahedron:'Tetrahedron',cube:'Cube',octahedron:'Octahedron',icosahedron:'Icosahedron',dodecahedron:'Dodecahedron'}
const elements={tetrahedron:'Fire',cube:'Earth',octahedron:'Air',icosahedron:'Water',dodecahedron:'Aether'}
const construction={
  tetrahedron:'Four alternating corners of the cube form this tetrahedron. The four amber corners form its opposite.',
  cube:'Each set of four alternating corners forms a regular tetrahedron. Together they use all eight vertices of the cube.',
  octahedron:'Each tip of the octahedron sits at the center of a face of the blue cube.',
  icosahedron:'Three perpendicular golden rectangles give the twelve vertices. The ratio of long to short sides is φ ≈ 1.618.',
  dodecahedron:'Eight of these twenty vertices form the blue cube. Both solids have the same center and circumradius.'
}
const phi=(1+Math.sqrt(5))/2
const goldenContact=Math.atan(1/(Math.sqrt(3)*phi**3))/rad
const edgeTurn={cube:30,tetrahedron:60,octahedron:30,icosahedron:goldenContact,dodecahedron:goldenContact}
const faces={3:'triangle',4:'square',5:'pentagon'}
const root=document.getElementById('solids')
const $=id=>root.querySelector('#ps'+id)
const buttons=(data,fn)=>root.querySelectorAll('[data-'+data+']').forEach(fn)
const defaults=()=>({key:'cube',mode:'dual',az:-46,el:12,zoom:1,face:0,shell:false,fill:true,angle:0,fit:'sphere'})
const state=defaults()
let mesh,scene,pick,observer,animation,drag

function mount(){
  root.innerHTML=`
    <div class="psHeading">
      <div><h1>Platonic solids</h1><p>Five regular polyhedra in the folded shell’s cube frame</p></div>
      <div><button id="psReset">Reset</button> <button id="psExport">Export JSON ↓</button></div>
    </div>
    <div class="psChoices" role="group" aria-label="Solid">
      ${Object.entries(solids).map(([k,m])=>`<button data-solid="${k}">
        ${icon(m)}<span>${names[k]}<small>${elements[k]}</small></span></button>`).join('')}
    </div>
    <div class="psBody">
      <section class="panel psViewer">
        <div class="bar">
          <div class="modes" role="group" aria-label="Display">
            <button data-display="solid">Solid</button><button data-display="dual">Dual</button><button data-display="build">Construction</button>
          </div>
          <div class="psViews">
            <button data-look="oblique">Oblique</button><button data-look="top">Top</button><button data-look="side">Side</button>
            <button id="psSpin" aria-pressed="false">▶ Orbit</button>
          </div>
        </div>
        <div class="stage">
          <canvas id="psCanvas" tabindex="0" aria-label="Solid in 3D. Use the arrow keys to orbit and plus or minus to zoom."></canvas>
          <div id="psLegend"></div>
          <div class="psZoom"><button id="psMinus" aria-label="Zoom out">−</button><button id="psPlus" aria-label="Zoom in">+</button></div>
        </div>
        <div class="psTools">
          <label><input type="checkbox" id="psFill">Shade faces</label>
          <label><input type="checkbox" id="psShell">Tri-Octagon shell</label>
          <small id="psHint"></small>
        </div>
      </section>
      <aside>
        <section class="panel psInfo" aria-live="polite">
          <div><h2 id="psName"></h2><span id="psSymbol" title="Sides per face, faces per vertex"></span></div>
          <div id="psCount"></div>
          <dl id="psStats"></dl>
        </section>
        <section class="panel psExplain">
          <h3 id="psLabel"></h3><p id="psText"></p>
          <div id="psFaces">
            <button id="psPrev" aria-label="Previous face">‹</button>
            <output id="psFace"></output>
            <button id="psNext" aria-label="Next face">›</button>
            <button id="psAlign">Face on</button>
          </div>
        </section>
        <section class="panel psFit">
          <h3>Shell alignment</h3>
          <label>Radius<select id="psFit">
            <option value="sphere">Panel distance</option><option value="contact">First contact</option><option value="tips">Shell vertex radius</option>
          </select></label>
          <label>Axial turn <output id="psAngle"></output></label>
          <input type="range" id="psTurn" min="0" max="360" step="any" aria-label="Axial turn in degrees">
          <div class="psSteps">${[0,15,45,120].map(n=>`<button data-turn="${n}">${n?'+':''}${n}°</button>`).join('')}</div>
          <button id="psContact">Show edge contact</button>
          <p id="psNote"></p>
        </section>
      </aside>
    </div>`
  buttons('solid',b=>{
    b.style.setProperty('--tint',colors[b.dataset.solid])
    b.onclick=()=>{state.key=b.dataset.solid;refresh(true)}
  })
  buttons('display',b=>b.onclick=()=>{state.mode=b.dataset.display;refresh(state.mode==='dual')})
  buttons('look',b=>b.onclick=()=>{
    pause()
    const [az,el]={oblique:[-46,12],top:[0,90],side:[0,0]}[b.dataset.look]
    Object.assign(state,{az,el,zoom:1});draw()
  })
  buttons('turn',b=>b.onclick=()=>{
    const step=Number(b.dataset.turn)
    state.angle=step?(state.angle+step)%360:0
    refresh()
  })
  $('Contact').onclick=()=>{
    Object.assign(state,{angle:edgeTurn[state.key],fit:'contact',shell:true,mode:'solid',zoom:1})
    refresh()
  }
  $('Reset').onclick=()=>{pause();Object.assign(state,defaults());refresh(true)}
  $('Export').onclick=save
  $('Fill').onchange=e=>{state.fill=e.target.checked;draw()}
  $('Shell').onchange=e=>{state.shell=e.target.checked;refresh()}
  $('Fit').onchange=e=>{state.fit=e.target.value;state.shell=true;refresh()}
  $('Turn').oninput=e=>{state.angle=Math.round(Number(e.target.value));refresh()}
  $('Prev').onclick=()=>selectFace(state.face-1)
  $('Next').onclick=()=>selectFace(state.face+1)
  $('Align').onclick=()=>{
    pause()
    const [x,y,z]=scene.centers[state.face]
    state.az=Math.atan2(x,-y)/rad
    state.el=Math.atan2(z,Math.hypot(x,y))/rad
    draw()
  }
  bindCamera()
  observer=new ResizeObserver(draw)
  observer.observe($('Canvas'))
}

const fixed=x=>x.toFixed(5)
function refresh(nearest=false){
  const {key,angle,fit,mode,shell,az,el}=state
  scene=placement(mesh,key,angle,fit)
  const {model,radius,centers,touches}=scene
  const {vertices,edges,faces:polygons,dual}=model
  if(nearest){
    const a=az*rad,b=el*rad
    const depth=centers.map(([x,y,z])=>(x*Math.sin(a)-y*Math.cos(a))*Math.cos(b)+z*Math.sin(b))
    state.face=depth.indexOf(Math.max(...depth))
  }
  root.style.setProperty('--solid',colors[key])
  buttons('solid',b=>b.setAttribute('aria-pressed',b.dataset.solid===key))
  buttons('display',b=>{
    const on=b.dataset.display===mode
    b.classList.toggle('on',on);b.setAttribute('aria-pressed',on)
  })
  $('Shell').checked=shell
  $('Fill').checked=state.fill
  $('Turn').value=angle
  const degrees=n=>Number(n.toFixed(5))+'°'
  $('Angle').textContent=degrees(angle)
  $('Contact').textContent='Edge contact at '+degrees(edgeTurn[key])
  $('Fit').value=fit
  $('Name').textContent=key==='cube'?'Cube (hexahedron)':names[key]
  const p=polygons[0].length,q=model.dualFaces[0].length
  $('Symbol').textContent='{'+p+', '+q+'}'
  const counts=[['Vertices',vertices.length],['Edges',edges.length],['Faces',polygons.length]]
  $('Count').innerHTML=counts.map(([label,n])=>`<span><b>${n}</b>${label}</span>`).join('')
  const stats=[['Edge length',fixed(radius*model.edgeLength)],['Circumradius',fixed(radius)],
    ['Inradius',fixed(radius*model.inradius)],['Interior dihedral',model.dihedral.toFixed(2)+'°']]
  $('Stats').innerHTML=stats.map(([label,v])=>`<dt>${label}</dt><dd>${v}</dd>`).join('')
  $('Legend').innerHTML='<span>'+names[key]+'</span>'+(mode==='dual'?'<span>'+names[dual]+' dual</span>':'')+(shell?'<span class="psPanel">Shell</span>':'')
  $('Label').textContent={solid:'Regular faces',dual:'Dual · '+names[dual],build:'Construction'}[mode]
  $('Text').textContent={
    solid:`${q} regular ${faces[p]}s meet at each vertex. The counts satisfy Euler’s formula, ${vertices.length} − ${edges.length} + ${polygons.length} = 2.`,
    dual:`Each face center becomes a vertex of the inscribed ${names[dual].toLowerCase()}. Adjacent faces give an edge between their centers.`,
    build:construction[key]
  }[mode]
  $('Faces').hidden=mode!=='dual'
  $('Hint').textContent=mode==='dual'?'Drag to orbit · Click a face to inspect':'Drag to orbit · Scroll to zoom'
  const isEdge=touches.every(ids=>ids.length===2) && fit==='contact'
  if(mode==='solid' && isEdge){
    $('Label').textContent='Edge contact'
    $('Text').textContent=key==='tetrahedron'
      ? 'The base spans all three panels. Each corner sits on a seam, 0.00298 above its lower end. The apex extends beyond the upper rims.'
      : 'An edge lies in each panel. Turn the solid slightly either way to see which endpoint stays in contact.'
  }
  $('Note').textContent={
    sphere:'The vertices lie on the sphere tangent to all three panel planes.',
    contact:new Set(touches.flat()).size+' distinct vertices · A, B, C contacts '+touches.map(ids=>ids.length).join(' / '),
    tips:'All vertices share the shell’s vertex radius. The solid can cross the panels.'
  }[fit]
  selectFace(state.face)
}

function selectFace(i){
  const n=scene.model.faces.length
  state.face=(i+n)%n
  $('Face').textContent='Face '+(state.face+1)+' / '+n
  draw()
}

function draw(){
  if(scene&&!root.hidden)pick=paint($('Canvas'),mesh,state,scene)
}
export function pause(){
  cancelAnimationFrame(animation)
  animation=0
  if($('Spin')){
    $('Spin').textContent='▶ Orbit'
    $('Spin').setAttribute('aria-pressed','false')
  }
}

function bindCamera(){
  const canvas=$('Canvas')
  function zoom(by){
    state.zoom=Math.min(4,Math.max(.4,state.zoom*by))
    draw()
  }
  function orbit(dx,dy){
    state.az+=dx
    state.el=Math.max(-90,Math.min(90,state.el+dy))
    draw()
  }
  $('Plus').onclick=()=>zoom(1.2)
  $('Minus').onclick=()=>zoom(1/1.2)
  $('Spin').onclick=()=>{
    if(animation)return pause()
    $('Spin').textContent='Ⅱ Pause'
    $('Spin').setAttribute('aria-pressed','true')
    let prev=performance.now()
    function spin(t){
      if(root.hidden)return pause()
      orbit(Math.min(100,t-prev)*.018,0);prev=t
      animation=requestAnimationFrame(spin)
    }
    animation=requestAnimationFrame(spin)
  }
  canvas.onpointerdown=e=>{
    if(e.button!==0||drag)return
    pause()
    drag={id:e.pointerId,x:e.clientX,y:e.clientY,az:state.az,el:state.el,moved:false}
    canvas.setPointerCapture(e.pointerId)
  }
  canvas.onpointermove=e=>{
    if(e.pointerId!==drag?.id)return
    const x=e.clientX-drag.x,y=e.clientY-drag.y
    if(!drag.moved&&Math.hypot(x,y)<4)return
    drag.moved=true
    orbit(drag.az-state.az-x*.45,drag.el-state.el+y*.45)
  }
  canvas.onpointerup=e=>{
    if(e.pointerId!==drag?.id)return
    if(!drag.moved&&state.mode==='dual'){
      const rect=canvas.getBoundingClientRect()
      const id=pick(e.clientX-rect.left,e.clientY-rect.top)
      if(id>=0)selectFace(id)
    }
    drag=null
  }
  canvas.onlostpointercapture=()=>{drag=null}
  canvas.onwheel=e=>{e.preventDefault();zoom(Math.exp(-e.deltaY*.001)) }
  canvas.onkeydown=e=>{
    const step={ArrowLeft:[-5,0],ArrowRight:[5,0],ArrowUp:[0,5],ArrowDown:[0,-5]}[e.key]
    if(step){e.preventDefault();pause();orbit(...step)}
    if(e.key==='+'||e.key==='=')zoom(1.2)
    if(e.key==='-')zoom(1/1.2)
  }
}

function save(){
  const {model,vertices,centers,radius,touches}=scene
  const data={
    solid:state.key,frame:'centered shell, unit width',indexBase:0,
    axialDegrees:state.angle,fit:state.fit,radius,edgeLength:radius*model.edgeLength,
    inradius:radius*model.inradius,dihedralDegrees:model.dihedral,
    vertices,edges:model.edges,faces:model.faces,panelContactVertices:touches,
    dual:{solid:model.dual,vertices:centers,edges:model.dualEdges,faces:model.dualFaces}
  }
  const link=document.createElement('a')
  link.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)],{type:'application/json'}))
  link.download='TriOcta-'+state.key+'-'+state.angle+'.json'
  link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000)
}

export function open(shell){
  if(location.hash!=='#solids')history.replaceState(null,'','#solids')
  mesh=shell
  if(!observer){mount();refresh(true)}
  else refresh()
}
