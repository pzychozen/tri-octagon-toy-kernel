import {instruments as geometry} from './atlas-research.js'
import {instruments as papers} from './atlas-papers.js'
import {instruments as desktop} from './atlas-desktop.js'
import {instruments as srg} from './atlas-srg.js'
import {instruments as cover} from './atlas-cover.js'
import {sources,esc,reference,pin} from './atlas-sources.js'
import {drawScene,drawPlot,color} from './atlas-view.js'
const groups=[
  ['Geometry',[geometry[0],geometry[1],geometry[4]]],
  ['Triad dynamics',[...cover,...papers,srg[2],desktop[0]]],
  ['Continuous clocks',[geometry[2],geometry[3],desktop[2]]],
  ['Recursive maps',[desktop[1],srg[0],srg[1]]]
]
const all=groups.flatMap(([,group])=>group)
const root=document.getElementById('atlas')
const $=id=>document.getElementById('ma'+id)
const saved=new Map()
let sweepHandle=0
function stopSweep(){
  cancelAnimationFrame(sweepHandle)
  sweepHandle=0
  if($('Sweep'))$('Sweep').textContent='Sweep'
}
function toggleSweep(){
  if(sweepHandle){stopSweep();return}
  const start=performance.now(),phase=Math.acos(1-2*values.u)
  $('Sweep').textContent='Hold'
  let previous=0
  function step(t){
    if(root.hidden||!$('Sweep')){stopSweep();return}
    if(t-previous>32){
      const next=.5-.5*Math.cos(phase+(t-start)*Math.PI/7200)
      $('Range-u').value=next
      values.u=$('Input-u').valueAsNumber=$('Range-u').valueAsNumber
      refresh();previous=t
    }
    sweepHandle=requestAnimationFrame(step)
  }
  sweepHandle=requestAnimationFrame(step)
}
let tool=all[0],values,result,observer,spinning=false,last,animation,view='tools'
const camera={az:-.43,el:.34,zoom:1}
const initial=a=>Object.fromEntries(a.controls.map(c=>[c.key,c.value]))
function download(data,ext){
  const a=document.createElement('a')
  a.href=URL.createObjectURL(new Blob([data],{type:ext==='csv'?'text/csv;charset=utf-8':'application/json'}))
  a.download='TriOcta-045-'+tool.id+'.'+ext;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)
}
function csv(){
  const rows=[['instrument','plot','series','x_label','x','y_label','y','inputs','revision']]
  const params=JSON.stringify(values)
  for(const p of result.plots)for(const s of p.series)s.x.forEach((x,i)=>rows.push([tool.id,p.title,s.name,p.xLabel,x,p.yLabel,s.y[i],params,pin]))
  download('\ufeff'+rows.map(row=>row.map(v=>'"'+String(v??'').replaceAll('"','""')+'"').join(',')).join('\r\n'),'csv')
}
function scene(){
  if(!$('Scene')||root.hidden)return
  drawScene($('Scene'),result.scene,camera)
}
function animate(t){
  if(!spinning||root.hidden)return
  if(last)camera.az+=Math.min(64,t-last)*.00033
  last=t;scene();animation=requestAnimationFrame(animate)
}
export function pause(){
  stopSweep()
  observer?.disconnect()
  spinning=false;last=0;cancelAnimationFrame(animation)
  if($('Spin'))$('Spin').textContent='Orbit'
}
function stage(){
  let drag
  const el=$('Scene')
  const stop=()=>{spinning=false;last=0;cancelAnimationFrame(animation);$('Spin').textContent='Orbit'}
  el.onpointerdown=e=>{stop();el.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,camera.az,camera.el]}
  el.onpointermove=e=>{
    if(!drag)return
    camera.az=drag[2]+(e.clientX-drag[0])*.009
    camera.el=Math.min(Math.PI/2,Math.max(-Math.PI/2,drag[3]+(e.clientY-drag[1])*.009))
    scene()
  }
  el.onlostpointercapture=()=>{drag=null}
  el.onwheel=e=>{e.preventDefault();camera.zoom=Math.min(3,Math.max(.55,camera.zoom*Math.exp(-e.deltaY*.001)));scene()}
  $('Spin').onclick=()=>{if(spinning){stop();return}spinning=true;$('Spin').textContent='Pause';animation=requestAnimationFrame(animate)}
  $('Top').onclick=()=>{stop();Object.assign(camera,{az:0,el:Math.PI/2,zoom:1});scene()}
  $('Front').onclick=()=>{stop();Object.assign(camera,{az:-.43,el:.34,zoom:1});scene()}
}
function render(){
  if(root.hidden||view!=='tools')return
  if(result.scene)scene()
  result.plots.forEach((p,i)=>drawPlot($('Plot'+i),p))
}
function refresh(){
  result=tool.compute({...values})
  saved.set(tool.id,{...values})
  $('Stats').innerHTML=result.metrics.map(([label,v])=>'<div><small>'+esc(label)+'</small><b>'+esc(v)+'</b></div>').join('')
  $('Notes').innerHTML=result.notes.map(n=>'<p>'+esc(n)+'</p>').join('')
  if(result.scene)$('Caption').textContent=result.scene.caption
  result.plots.forEach((p,i)=>{
    $('Title'+i).textContent=p.title
    $('Legend'+i).innerHTML=p.series.map((s,j)=>'<span><i style="background:'+color(s,j)+'"></i>'+esc(s.name)+'</span>').join('')
    $('Plot'+i).setAttribute('aria-label',p.title+' · '+p.xLabel+' vs '+p.yLabel)
  })
  render()
}
function fields(){
  stopSweep()
  $('Fields').innerHTML=tool.controls.map(c=>{
    const id='maInput-'+c.key
    const attr=' min="'+c.min+'" max="'+c.max+'" step="'+c.step+'" value="'+esc(values[c.key])+'"'
    const label='<label for="'+id+'">'+esc(c.label)+'</label>'
    if(c.options)return '<div>'+label+'<select id="'+id+'">'+Object.entries(c.options).map(([v,title])=>'<option value="'+esc(v)+'"'+(String(values[c.key])===v?' selected':'')+'>'+esc(title)+'</option>').join('')+'</select></div>'
    return '<div><div class="ma-field">'+label+'<input id="'+id+'" type="number"'+attr+'></div><input aria-label="'+esc(c.label)+' slider" type="range" id="maRange-'+c.key+'"'+attr+'></div>'
  }).join('')
  tool.controls.forEach(c=>{
    const input=$('Input-'+c.key),slider=$('Range-'+c.key)
    if(c.options)input.onchange=()=>{values[c.key]=input.value;refresh()}
    else{
      const apply=v=>{
        if(c.key==='u')stopSweep()
        if(!Number.isFinite(v)||v<c.min||v>c.max){input.value=values[c.key];return}
        slider.value=v
        // Respect the instrument sampling steps, including integer-only controls.
        values[c.key]=input.valueAsNumber=slider.valueAsNumber
        if(tool.id==='edge-rays'&&c.key==='ell')values.state=$('Input-state').value='manual'
        refresh()
      }
      input.onchange=()=>apply(input.valueAsNumber)
      slider.oninput=()=>apply(slider.valueAsNumber)
    }
  })
  refresh()
}
function instrument(){
  values=saved.get(tool.id)||initial(tool)
  const visual=['crystal','edge-rays','face-transport'].includes(tool.id)
  const refs=tool.sources.map(s=>'<div>'+reference(s.path,s.label)+'<small>'+esc(s.locator)+'</small>'+(s.path.startsWith('Desktop/')?'<small>'+esc(s.path)+'</small>':'')+'</div>').join('')
  const sceneBox=visual?'<section class="panel ma-space"><div class="ma-camera"><button id="maSpin">Orbit</button><button id="maTop">Top</button><button id="maFront">Reset view</button></div><canvas id="maScene" aria-label="Drag to orbit, scroll to zoom"></canvas><div id="maCaption"></div></section>':''
  $('Desk').innerHTML='<div class="ma-intro"><h1 id="maTitle">'+esc(tool.title)+'</h1><p>'+esc(tool.summary)+'</p><div class="ma-eq">'+esc(tool.formula)+'</div></div>'+
    '<div class="ma-layout"><div class="panel ma-params"><div class="ma-flex"><h3>Parameters</h3><button id="maReset">Reset</button></div><div id="maFields"></div>'+
    '<h3>Compare presets</h3><div class="ma-preset">'+tool.presets.map(({name},i)=>'<button data-preset="'+i+'">'+esc(name)+'</button>').join('')+'</div></div>'+
    '<div class="ma-results"><div id="maStats" class="panel"></div><div class="ma-panels'+(visual?' with3d':'')+'">'+sceneBox+
    [0,1].map(i=>'<section class="panel ma-chart"><h2 id="maTitle'+i+'"></h2><div id="maLegend'+i+'" class="ma-legend"></div><div><canvas id="maPlot'+i+'"></canvas></div></section>').join('')+
    '</div></div></div><div class="ma-below"><div><h3>Reading the result</h3><div id="maNotes"></div></div><div><h3>Primary sources</h3><div id="maRefs">'+refs+'</div></div></div>'
  $('Reset').onclick=()=>{values=initial(tool);fields()}
  root.querySelectorAll('[data-preset]').forEach(b=>b.onclick=()=>{
    values={...initial(tool),...tool.presets[+b.dataset.preset].values}
    fields()
  })
  if(visual)stage()
  if(tool.id==='crystal'){
    $('Spin').insertAdjacentHTML('afterend','<button id="maSweep" title="Sweep crystal offset for comparison only">Sweep</button>')
    $('Sweep').onclick=toggleSweep
  }
  fields()
  for(let i=0;i<2;i++){
    const canvas=$('Plot'+i)
    canvas.onpointermove=e=>drawPlot(canvas,result.plots[i],{x:e.offsetX,y:e.offsetY})
    canvas.onpointerleave=()=>drawPlot(canvas,result.plots[i])
  }
  observer=new ResizeObserver(render)
  observer.observe($('Plot0'));observer.observe($('Plot1'))
  if(visual)observer.observe($('Scene'))
}
export function open(id){
  pause()
  if(id)view=id==='sources'?'sources':'tools'
  if(id&&id!==tool.id)Object.assign(camera,{az:-.43,el:.34,zoom:1})
  tool=all.find(a=>a.id===id)||tool
  const active=view==='tools'
  root.innerHTML='<section class="ma-head"><div class="ma-flex"><h2>Math atlas</h2><small>045</small></div><div class="modes"><button id="maTools" class="'+(active?'on':'')+'">Instruments · '+all.length+'</button><button id="maSources" class="'+(active?'':'on')+'">Sources</button></div><small class="ma-status">Isolated observations · '+pin.slice(0,8)+'</small>'+
    (active?'<div class="ma-flex ma-download"><button id="maCSV">Plots CSV</button><button id="maJSON">Export JSON ↓</button></div>':'')+'</section>'+
    (active?'<div class="ma-body"><aside class="ma-sidebar panel">'+groups.map(([name,list])=>'<h3>'+name+'</h3>'+list.map(a=>'<button data-study="'+a.id+'" class="'+(a===tool?'on':'')+'">'+esc(a.title)+'</button>').join('')).join('')+'</aside>'+
      '<div class="ma-main"><select id="maPicker" aria-label="Instrument">'+all.map(a=>'<option value="'+a.id+'"'+(tool===a?' selected':'')+'>'+esc(a.title)+'</option>').join('')+'</select><section id="maDesk"></section></div></div>':'<section id="maIndex"></section>')
  $('Tools').onclick=()=>open(tool.id)
  $('Sources').onclick=()=>open('sources')
  if(!active){sources($('Index'),all,open);return}
  root.querySelectorAll('[data-study]').forEach(b=>b.onclick=()=>open(b.dataset.study))
  $('Picker').onchange=e=>open(e.target.value)
  $('CSV').onclick=csv
  $('JSON').onclick=()=>download(JSON.stringify({revision:pin,study:tool.id,title:tool.title,formula:tool.formula,sources:tool.sources,inputs:values,result},null,2),'json')
  instrument()
}
