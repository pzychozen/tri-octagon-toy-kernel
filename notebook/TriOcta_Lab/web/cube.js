import {V,I,frame,geometry,flags,parity,eased,phaseFor} from './cube-math.js'
import {compare,boundaryPair,pattern} from './cube-codes.js'
import {spatial,rhythm,graph,lattice} from './cube-plots.js'
import {instruments,harmonicWorkspace} from './harmonics.js'
import {portalGate,gateViews} from './portal-gate.js'

const views=['cube','cube-arcs','cube-symmetry','cube-network','cube-spin',...Object.keys(instruments),...Object.keys(gateViews)]
const names=['Nested cubes','Sphere & arcs','Channel symmetry','Boundary lab']
const fits={nested:'Inside both shells',paired:'One sphere per shell',contact:'Spinning contact',square:'Square on rim'}
const motions={fixed:'Still shells',twist:'Counter-turn',together:'Turn together'}
const actions={swap:'Swap channels 0 ↔ 2',turn:'Rotate axes 120°',mirror:'Mirror axes 0 ↔ 2'}
const diagonals=['0 – 7','1 – 6','2 – 5','3 – 4']
const $=id=>document.getElementById('cu'+id)
const row=(title,value)=>'<div class="row"><span>'+title+'</span><b>'+value+'</b></div>'
const note=text=>'<p>'+text+'</p>', title=text=>'<h3>'+text+'</h3>'
const big=text=>'<div class="reading">'+text+'</div>'
const fmt=x=>Math.abs(x)<1e-10?'0.00000':x.toFixed(5)
const deg=x=>x.toFixed(1)+'°'
const opt=(options,v)=>Object.entries(options).map(([key,label])=>'<option value="'+key+'"'+(key==v?' selected':'')+'>'+label+'</option>').join('')
const select=(id,label,options,v)=>'<label>'+label+'<select id="cu'+id+'">'+opt(options,v)+'</select></label>'
const button=(id,label,style='')=>'<button id="cu'+id+'" class="'+style+'">'+label+'</button>'
const range=(id,label,min,max,step,v)=>'<label>'+label+'<output id="cu'+id+'Out">'+v+'</output><input type="range" id="cu'+id+'" min="'+min+'" max="'+max+'" step="'+step+'" value="'+v+'"></label>'
const group=s=>'<div class="cuGroup">'+s+'</div>'
const check=(id,label,on)=>'<label class="cuCheck"><input type="checkbox" id="cu'+id+'"'+(on?' checked':'')+'>'+label+'</label>'
const flagGrid=()=>'<div id="cuFlags">'+flags.map(f=>'<button data-flag="'+f.id+'">'+f.id+'</button>').join('')+'</div>'
function initial(){
  return {page:0,fit:'nested',theta:0,shell:0,share:0,s:+document.getElementById('scale').value,
    motion:'fixed',speed:15,ease:false,az:44,tilt:57,zoom:1,inner:true,outer:true,dual:false,labels:true,
    sphere:false,arcs:false,panels:true,guides:false,flag:0,action:'swap',hand:1,
    diags:V.map(()=>0),mask:0,cell:0,normal:false,example:1}
}
function boxInfo(S,B){
  const test=S.normal?B.normal:B.changed
  S.example=Math.min(S.example,test.completions-1)
  return {test,words:pattern(test.hiddenBasis,S.example)}
}
const faceName=f=>((f.v>>f.j)&1?'−':'+')+'XYZ'[f.j]
function flagInfo(f){
  return title('Oriented lens')+big(f.v+' → '+f.end)+row('Flag · owner',f.id+' · '+faceName(f))+
    row('Boundary circle',((f.v>>f.k)&1?'−':'+')+'XYZ'[f.k])+row('Reverse flag',f.rev)+
    row('Same start',I.filter(j=>j!==f.j).map(j=>8*j+f.v).join('  ·  '))+
    title('Fold labels')+row('Gray slot',f.slot)+row('Historical angle',f.angle+'°')+
    note('The Gray slot relates labels on the sphere to the fold. Its angle is independent of the current spin.')+
    note('Mint follows the selected arc. Amber returns along its partner on a different circle. Select a curve or a flag number.')
}
function measure(S,G){
  const [outer,inner]=G.layers,c=outer.checks,contact=S.fit==='contact',square=S.fit==='square'
  const m=Math.max(...c.map(x=>x.excess)),a=Math.max(...c.map(x=>x.arcExcess))
  const kind=c[0].ids.length===2?'Three edges':parity(c[0].ids[0])>0?'A corners':'B corners'
  const margin=l=>Math.min(...l.checks.map(x=>x.margin))
  const gap=(key,value)=>row(key,Math.abs(value)<1e-10?'touch':fmt(Math.abs(value))+(value>0?' past':' clear'))
  return title('Outer · inner')+big(contact?kind:square?'Rim square':S.fit==='nested'?'Nested fit':'Paired fit')+
    row('Shell width',fmt(outer.w)+' / '+fmt(inner.w))+row('Radius',fmt(outer.r)+' / '+fmt(inner.r))+
    row('Side',fmt(outer.r*2/Math.sqrt(3))+' / '+fmt(inner.r*2/Math.sqrt(3)))+
    title('Finite octagons')+(contact?
      c.map((p,j)=>row('Panel '+j,(p.margin>=0&&inner.checks[j].margin>=0?'✓  ':'Outside ')+p.ids.join(' – '))).join('')+
      row('Edge margin',fmt(margin(outer))+' / '+fmt(margin(inner)))+
      note('Each marker touches its own panel. Margin measures the shortest inward distance to a side line.'):
      square?row('Wire crossings',c.reduce((sum,p)=>sum+p.crossings.length,0)+' per cube')+
        note('A face points along the axis. The four projected corners lie on the red rim in the axial view. Panel overlap is intentional.'):
        note(S.fit==='nested'?'The outer sphere touches the inner panel centers. Both cube sizes follow s.':'Each sphere touches its own panel centers. The outer size stays fixed.'))+
    title('Outer layer · plane tests')+gap('Wires',m)+gap('Circle arcs',a)+gap('Wires vs inner',-G.innerGap)+
    note(contact?(S.arcs?'Pink segments extend past the panels. Pink dots mark crossings away from corners.':'The wires touch their panels. Turn on Arcs to see where the circles cross them.'):
      'Distances use the supporting planes. Arcs and straight cube edges are measured separately.')+
    (square?'':title('Tetrahedral labels')+row('A · even','0  6  5  3')+row('B · odd','7  1  2  4'))
}
function symmetryInfo(S,T){
  const f=flags[S.flag],a=T.map[S.flag],b=T.map[f.rev]
  return title('Preserved links')+big(T.preserved[1]+' / 12')+row('Reverse pairs',T.preserved[1]+' / 12')+
    row('Same start',T.preserved[0]+' / 24')+title('Image of '+(S.hand>0?'positive':'negative')+' code')+
    row('In positive',T.plus+' / 4096')+row('In negative',T.minus+' / 4096')+
    note('These two counts overlap. Both sets contain 1,024 common words.')+title('Selected pair')+
    row('Original',S.flag+' ↔ '+f.rev)+row('Transformed',a+' ↔ '+b)+row('Fixed partner of '+a,flags[a].rev)+
    note({turn:'Cycling both the bits and the blocks preserves all directed pairings.',
      swap:'Only the channel blocks move. Word membership survives even though every reverse pair changes.',
      mirror:'The mirror changes both bits and blocks. Holding the outward convention fixed exchanges the two hands.'}[S.action])+
    note('Pairs are compared at fixed labels. Relabelling preserves the abstract graph.')
}
function networkInfo(S,B,words){
  const a=B.normal,b=B.changed
  return title('Normal · reconnected')+big(a.completions+' → '+b.completions)+
    note('Internal completions of a reachable boundary under each rule.')+
    row('Total dimension',a.total+' / '+b.total)+row('Hidden dimension',a.hidden+' / '+b.hidden)+
    row('Boundary dimension',a.boundary+' / '+b.boundary)+row('Shared boundary dim.',B.shared)+
    row('Shared fraction','1/'+2**(a.boundary-B.shared)+' · 1/'+2**(b.boundary-B.shared))+
    title('Zero exterior example')+row('Exterior bits set','0 / 96')+row('Occupied seams',words.reduce((n,w)=>n+w.toString(2).split('1').length-1,0)/2+' / 48')+
    title('Cell '+S.cell+' · port bits')+I.map(j=>row('Channel '+j,V.map(v=>(words[S.cell]>>(8*j+v))&1).join(' '))).join('')+
    note('Each row runs from vertex 0 to 7. Lit dots are internal ones. Lines count matching ones between adjacent cells.')+
    note('Static binary solutions on eight adjacent cells. No time evolution or memory lifetime is assumed.')
}
function spatialControls(S){
  const contact=S.fit==='contact'
  const settings=select('Fit','Placement',fits,S.fit)+
    (S.page===0?group(button('Drawing','Your drawing')+button('Twist','Spin & resize','cuAccent')):'')+
    group(button('Rhombi','Rhombi & lenses ↗')+button('Pins','Pin clocks ↗'))+
    range('Scale','Inner scale s',.5,.99,.01,S.s)+group(button('Small','0.78')+button('Default','0.84'))+
    select('Motion','Rotation',motions,S.motion)+(contact?select('Share','Resize',{'0':'Cubes only','0.5':'Cubes and shells','1':'Shells only'},S.share):'')
  return settings+(S.page===1?title('24 flags · by channel')+flagGrid()+group(button('Reverse','Follow partner')+button('Next','Same start')):'')+
    title('Display')+'<div class="cuChecks">'+check('outer','Outer',S.outer)+check('inner','Inner',S.inner)+
    check('panels','Panels',S.panels)+check('labels','Labels',S.labels)+check('dual','Tetrahedra',S.dual)+
    check('sphere','Sphere',S.sphere)+(S.page===0?check('arcs','Arcs',S.arcs):'')+
    (S.fit!=='square'?check('guides','Squares',S.guides):'')+(contact?check('ease','Ease turns',S.ease):'')+'</div>'+
    note(S.page===1?'The selected layer uses the outer cube when both are visible.':contact?
      'Size follows the relative turn. The same ratio repeats every 60°. Labels return at 360°.':
      'Choose Spinning contact for continuous size changes at the three panels.')
}
function networkControls(S){
  return select('Rule','Show example for',['Normal matching','Reconnected'],S.normal?0:1)+
    title('Cell by number')+'<div id="cuCells">'+V.map(i=>'<button data-cell="'+i+'" class="'+(i===S.cell?'cuActive':'')+'">'+i+(S.mask>>i&1?' −':' +')+'</button>').join('')+'</div>'+
    select('Sign','Hand at cell '+S.cell,['Positive','Negative'],(S.mask>>S.cell)&1)+
    select('Diagonal','Reconnect along',diagonals,S.diags[S.cell])+button('All','Apply this diagonal to all')+
    title('Box settings')+group(button('Even','All positive')+button('Mixed','Alternating'))+
    note('Select a cell in the diagram or above. Each diagonal swaps three pairs of slots inside that cell. Normal matching leaves the slots in place.')
}
function playback(S){
  return '<div class="cuStrip"><span>Relative turn <b id="cuAngle"></b></span><span id="cuGain"></span><span>Shell <b id="cuShell"></b></span></div>'+
    '<div id="cuTrace"><canvas id="cuCurve" aria-label="Relative radius per shell width versus angle"></canvas></div>'+
    '<div id="cuTransport">'+button('Play','▶ Play','cuAccent')+button('Direction',S.speed<0?'↻':'↺')+
    '<input aria-label="Relative rotation" id="cuTheta" type="range" min="0" max="360" step="0.1" value="'+S.theta+'">'+
    '<select id="cuSpeed" aria-label="Speed">'+opt({1:'1°/s',5:'5°/s',15:'15°/s',30:'30°/s',60:'60°/s'},Math.abs(S.speed))+'</select></div>'+
    '<div id="cuStops">'+[0,15,30,45,60,90,120,360].map(a=>'<button data-stop="'+a+'">'+a+'°</button>').join('')+'</div>'
}

export function cubeWorkspace(mesh,navigate){
  const root=document.getElementById('cubeLab')
  const harmonic=harmonicWorkspace(root,navigate)
  const bridge=portalGate(root,navigate)
  let instrument=null
  let F,S=initial(),G,T,B,hits=[],drag=null,raf=0,last=0,phase=0
  document.getElementById('scale').addEventListener('input',e=>{S.s=+e.target.value})
  const visible=()=>!root.hidden&&!root.closest('main').hidden
  function pause(){
    harmonic.pause()
    bridge.pause()
    cancelAnimationFrame(raf);raf=last=0
    if($('Play'))$('Play').textContent='▶ Play'
  }
  function animate(t){
    if(!visible())return pause()
    const delta=last?Math.min(.08,(t-last)/1000)*S.speed:0
    last=t
    if(S.motion==='together')S.shell=(S.shell+360+delta)%360
    else{
      phase+=delta
      const next=S.ease?eased(phase):phase
      const diff=next-S.theta
      if(S.motion==='twist')S.shell=(S.shell+360-.5*diff)%360
      S.theta=(next+360)%360
      phase-=next-S.theta
    }
    paint();raf=requestAnimationFrame(animate)
  }
  function play(){
    if(raf)return pause()
    phase=S.ease?phaseFor(S.theta):S.theta
    $('Play').textContent='Ⅱ Pause'
    raf=requestAnimationFrame(animate)
  }
  function setScale(value){
    const scale=document.getElementById('scale')
    S.s=value;scale.value=value;scale.dispatchEvent(new Event('input'))
    $('Scale').value=value;$('ScaleOut').textContent=value.toFixed(2);paint()
  }
  function paint(){
    if(!visible()||!F||!$('Canvas'))return
    const cv=$('Canvas')
    let html=''
    if(S.page<2){
      $('ScaleOut').textContent=S.s.toFixed(Math.abs(S.s*100-Math.round(S.s*100))<1e-9?2:6)
      G=geometry(F,S.fit,S.s,S.theta,S.share)
      hits=spatial(cv,F,S,G)
      rhythm($('Curve'),F,S)
      $('Angle').textContent=deg(S.theta)
      $('Theta').value=S.theta
      $('Gain').textContent=S.fit==='contact'?'r/w vs 0°   '+(100*G.gain).toFixed(2)+'%':'Fixed size'
      $('Shell').textContent=deg(S.shell)
      html=S.page?flagInfo(flags[S.flag])+title('Outermost visible arcs')+
        row('Max past plane',fmt(Math.max(...G.layers[S.outer?0:1].checks.map(x=>x.arcExcess))))+
        note(S.fit==='contact'?'Pink segments extend past the panels. Pink dots mark crossings away from corners. Mint dots mark the wire contacts.':'Negative values indicate clearance.'):measure(S,G)
    }else if(S.page===2){
      graph(cv,T,S.flag)
      html=symmetryInfo(S,T)
    }else{
      const {words,test}=boxInfo(S,B)
      hits=lattice(cv,words,S)
      $('Example').max=test.completions-1
      $('Example').value=S.example
      $('ExampleOut').textContent=(S.example+1)+' / '+test.completions
      html=networkInfo(S,B,words)
    }
    if($('Info').dataset.last!==html){$('Info').innerHTML=html;$('Info').dataset.last=html}
    root.querySelectorAll('[data-flag]').forEach(b=>{
      const i=+b.dataset.flag
      b.classList.toggle('cuActive',i===S.flag)
      b.classList.toggle('cuPartner',i===flags[S.flag].rev)
    })
  }
  function build(){
    pause()
    harmonic.close();bridge.close();instrument=null
    document.getElementById('obsSource').textContent='043 · Independent geometry'
    const space=S.page<2,box=S.page===3
    if(box)B=boundaryPair(S.mask,S.diags)
    if(S.page===2)T=compare(S.action,S.hand)
    const ctl=space?spatialControls(S):box?networkControls(S):
      select('Action','Label transformation',actions,S.action)+select('Hand','Source code',{'1':'Positive','-1':'Negative'},S.hand)+
      title('Select a source flag')+flagGrid()+button('Reverse','Follow partner')+
      note('Each group of three labels starts at one cube vertex. The bright line shows the selected pair after the transformation.')
    const footer=space?playback(S):box?
      range('Example','Internal pattern · exterior fixed to zero',0,boxInfo(S,B).test.completions-1,1,S.example)+
      group(button('PrevCase','← Previous')+button('NextCase','Next pattern →')):
      '<div class="cuStrip"><span>Original links in gray</span><span>Retained in mint</span><span>Changed in amber</span></div>'
    const description=['Two sizes · one center','6 circles · 12 lenses · 8 corners','24 flags · 36 labelled links','2 × 2 × 2 · open boundary'][S.page]
    root.innerHTML='<div class="cuTop"><div class="modes">'+names.map((v,i)=>'<button class="'+(i===S.page?'on':'')+'" data-cu="'+i+'">'+v+'</button>').join('')+
      button('Gate','Inner gate ↗')+button('Bridge','Portal gate ↗')+button('Harmonics','Harmonics ↗')+'</div>'+button('Export','Export JSON ↓')+'</div>'+
      '<section class="panel cuSide"><div class="subhead"><h2>'+names[S.page]+'</h2>'+button('Reset','Reset','plain')+'</div><div class="scroller">'+ctl+'</div></section>'+
      '<section id="cuMiddle" class="panel"><div class="bar"><small>'+description+'</small>'+
      (space?group(button('Axial','Axial')+button('Orbit','3D view')+button('ZoomOut','−')+button('ZoomIn','+')):'')+'</div>'+
      '<div id="cuStage"><canvas id="cuCanvas" aria-label="'+names[S.page]+' diagram"></canvas></div>'+
      '<div id="cuLegend">'+(space?'<span><i></i>Outer</span><span><em class="warm"></em>Inner</span><span>Drag to orbit · Scroll to zoom</span>':box?'Select a cell · Rows show channels 0, 1 and 2':'Groups v0 – v7 · Colors follow channels 0, 1 and 2')+'</div>'+
      '<div id="cuFooter">'+footer+'</div></section>'+
      '<aside class="panel cuSide"><div class="subhead"><h2>'+['Contact & size','Flag inspector','Label comparison','Boundary space'][S.page]+'</h2><small>043</small></div><div id="cuInfo" class="scroller"></div></aside>'
    bind()
    paint()
  }
  function preset(sketch){
    S={...initial(),fit:sketch?'nested':'contact',guides:sketch,az:60,tilt:0,
      motion:sketch?'fixed':'twist',share:sketch?0:.5,ease:!sketch}
    build()
    if(!sketch)play()
  }
  function angle(a){
    pause()
    if(S.motion==='twist')S.shell=(S.shell+360-(a-S.theta)/2)%360
    S.theta=a;paint()
  }
  function bind(){
    const click=(key,fn)=>{if($(key))$(key).onclick=fn}
    const change=(key,fn)=>{if($(key))$(key).onchange=e=>fn(e.target.value)}
    const slide=(key,fn)=>{if($(key))$(key).oninput=$(key).onchange=e=>fn(+e.target.value)}
    root.querySelectorAll('[data-cu]').forEach(b=>b.onclick=()=>page(+b.dataset.cu))
    root.querySelectorAll('[data-stop]').forEach(b=>b.onclick=()=>angle(+b.dataset.stop))
    root.querySelectorAll('[data-flag]').forEach(b=>b.onclick=()=>{S.flag=+b.dataset.flag;paint()})
    root.querySelectorAll('[data-cell]').forEach(b=>b.onclick=()=>{S.cell=+b.dataset.cell;build()})
    root.querySelectorAll('[type=checkbox]').forEach(b=>b.onchange=()=>{
      const key=b.id.slice(2)
      S[key]=b.checked
      if(key==='ease')phase=S.ease?phaseFor(S.theta):S.theta
      if(!S.outer&&!S.inner){
        const other=key==='inner'?'outer':'inner'
        S[other]=$(other).checked=true
      }
      paint()
    })
    click('Reset',()=>{const p=S.page;S=initial();page(p)})
    click('Export',save)
    click('Gate',()=>open('cube-gate'))
    const launchObserver=anchor=>window.open('rhombic.html?scale='+S.s+anchor,'_blank','noopener')
    click('Rhombi',()=>launchObserver(''))
    click('Pins',()=>launchObserver('#pins'))
    click('Bridge',()=>navigate('portal-gate'))
    click('Harmonics',()=>open('rings'))
    click('Drawing',()=>preset(true));click('Twist',()=>preset(false))
    click('Reverse',()=>{S.flag=flags[S.flag].rev;paint()})
    click('Next',()=>{S.flag=(S.flag+8)%24;paint()})
    change('Fit',fit=>{
      S.fit=fit;S.share=0;S.guides=false;S.motion='fixed';S.ease=false;S.shell=S.theta=0;S.az=60;S.tilt=0;S.zoom=S.page===1&&fit!=='square'?1.42:1
      build()
    })
    change('Action',v=>{S.action=v;build()})
    change('Hand',v=>{S.hand=+v;build()})
    change('Share',v=>{S.share=+v;paint()})
    change('Motion',v=>{S.motion=v;paint()})
    change('Speed',v=>{S.speed=Math.sign(S.speed)*v})
    click('Direction',()=>{S.speed*=-1;$('Direction').textContent=S.speed<0?'↻':'↺'})
    if($('Direction'))$('Direction').title='Reverse rotation'
    if($('ease'))$('ease').parentElement.title='Slow down at edge handoffs. The rate shown is the mean speed.'
    click('Play',play)
    click('Small',()=>setScale(.78));click('Default',()=>setScale(.84))
    slide('Scale',setScale);slide('Theta',angle)
    if($('Curve'))$('Curve').onpointerdown=e=>angle(Math.max(0,Math.min(360,360*(e.offsetX-12)/($('Curve').clientWidth-24))))
    click('Axial',()=>{S.tilt=0;S.az=60;S.zoom=1;paint()})
    click('Orbit',()=>{S.tilt=57;S.az=44;S.zoom=S.page===1?1.65:1;paint()})
    click('ZoomIn',()=>zoom(1.18));click('ZoomOut',()=>zoom(1/1.18))
    const zoom=k=>{S.zoom=Math.min(4,Math.max(.5,S.zoom*k));paint()}
    change('Rule',v=>{S.normal=v==='0';S.example=1;build()})
    change('Sign',v=>{S.mask=(S.mask&~(1<<S.cell))|(+v<<S.cell);build()})
    change('Diagonal',v=>{S.diags[S.cell]=+v;S.normal=false;build()})
    click('All',()=>{S.diags.fill(S.diags[S.cell]);S.normal=false;build()})
    click('Mixed',()=>{S.mask=150;build()})
    click('Even',()=>{S.mask=0;build()})
    slide('Example',v=>{S.example=v;paint()})
    function step(k){
      const n=+ $('Example').max+1
      S.example=(S.example+k+n)%n;paint()
    }
    click('NextCase',()=>step(1));click('PrevCase',()=>step(-1))
    const canvas=$('Canvas')
    if(S.page<2)canvas.onwheel=e=>{e.preventDefault();zoom(Math.exp(-.001*e.deltaY))}
    canvas.onpointerdown=e=>{
      if(S.page===3){
        const h=hits.find(p=>Math.abs(e.offsetX-p.x)<=p.bw/2&&Math.abs(e.offsetY-p.y)<=p.bh/2)
        if(h){S.cell=h.id;build()}
      }else if(S.page<2){
        drag={x:e.clientX,y:e.clientY,az:S.az,t:S.tilt,moved:false}
        canvas.setPointerCapture(e.pointerId)
      }
    }
    canvas.onpointermove=e=>{
      if(!drag)return
      const x=e.clientX-drag.x,y=e.clientY-drag.y
      if(Math.hypot(x,y)>3)drag.moved=true
      if(!drag.moved)return
      S.az=drag.az+x*.46;S.tilt=Math.max(-180,Math.min(180,drag.t+y*.46));paint()
    }
    canvas.onpointerup=e=>{
      if(drag&&!drag.moved&&S.page===1){
        let best=12
        for(const p of hits){
          const d=Math.hypot(p.x-e.offsetX,p.y-e.offsetY)-p.z*.1
          if(d<best){best=d;S.flag=p.id}
        }
        paint()
      }
      drag=null
    }
    canvas.onpointercancel=()=>{drag=null}
  }
  function save(){
    pause()
    const data={study:'043',workspace:views[S.page],settings:S}
    if(S.page<2)Object.assign(data,{frame:'shell-local, before common turn',geometry:G,panels:F.panels,flags})
    if(S.page===2)Object.assign(data,{comparison:T,flags})
    if(S.page===3){
      const summary=({hiddenBasis,visibleBasis,...dims})=>dims
      Object.assign(data,{normal:summary(B.normal),reconnected:summary(B.changed),shared:B.shared,
        exterior:0,cellWords:boxInfo(S,B).words,order:'8j + v, bit 0 first'})
    }
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)],{type:'application/json'}))
    a.download='043-'+views[S.page]+'.json';a.click()
    setTimeout(()=>URL.revokeObjectURL(a.href),1500)
  }
  function page(p){
    if(p===1&&S.page!==1){
      S.zoom=S.fit==='square'?1:1.65;S.inner=false;S.outer=true;S.az=44;S.tilt=57
    }
    if(p===0&&S.page!==0){S.zoom=1;S.inner=S.outer=true}
    S.page=p;drag=null;build()
  }
  function open(view){
    if(!F)F=frame(mesh())
    if(!view&&instrument){document.getElementById('obsSource').textContent=bridge.visible()?'042 × 043 × 044 · Isolated':'043 × 044 · Observers';return}
    if(Object.hasOwn(gateViews,view)){
      pause();harmonic.close();instrument=view
      return bridge.open(F,view)
    }
    bridge.close()
    if(Object.hasOwn(instruments,view)){
      pause();instrument=view
      return harmonic.open(F,view,S,state=>{
        S={...S,fit:'contact',s:state.s,theta:state.theta,shell:state.shell,share:state.share,
          motion:state.motion,ease:state.ease,speed:state.speed*state.direction,outer:true,inner:true,arcs:false,guides:false}
        page(0)
      })
    }
    if(view==='cube-spin')return preset(false)
    page(views.includes(view)?views.indexOf(view):S.page)
  }
  new ResizeObserver(paint).observe(root)
  document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
  return {views,pause,open}
}
