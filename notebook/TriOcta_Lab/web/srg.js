import {setup} from './scene.js'
import {screen,detector} from './observers.js'

const $=name=>document.getElementById('sg'+name)
const mint='#5be2cd',amber='#ffb372',blue='#9db8ff',lilac='#cfabff',muted='#95aac5'
const tau=2*Math.PI
const labels=['0+','1+','2+','0−','1−','2−']
const percent=v=>(100*v).toFixed(2)+'%'
const number=v=>v===0?'0':Math.abs(v)<.0001?v.toExponential(3):v.toFixed(5)
const paths={
  helicity:['T+','T−','T+ other control'],
  corridor:['k = 0','k = 1','k = 2'],
  modes:['Center','Face A','Face B'],
  norm:['log₁₀ ‖ψ‖'],
  memory:['Core','Memory probe']
}
const colors={helicity:[mint,amber,muted],corridor:[mint,amber,blue],modes:[blue,mint,amber],norm:[mint],memory:[blue,lilac]}
const explain=[
  'The six amplitudes entering this transfer.',
  'Compress the two rows toward their symmetric modes. The complementary amplitude keeps 38.2%.',
  'Mix the two helicities at each fixed corridor. The raw norm is preserved.',
  'Apply a −120° phase step per corridor and opposite helicity phases. Interference can change without changing node powers.',
  'Reinforce the symmetric mode and damp the complement. These raw amplitudes start the next transfer.'
]
function meters(title,names,vals,cols,id){
  return `<section><h3>${title}</h3>${names.map((name,k)=>`<div class="sgMeter"><span>${name}</span>
    <div><div style="width:${Math.min(100,vals[k]*100)}%;background:${cols[k]}"></div></div>
    <b id="sg${id}${k}">${percent(vals[k])}</b></div>`).join('')}</section>`
}

// These are labeled state coordinates, not vertices attached to the folded shell.
function drawDiagram(trace,i,grid,selected){
  const spots=labels.map((_,j)=>{
    const angle=tau*(j%3)/3+(j>=3?Math.PI:0)
    return grid?[166*((j%3)-1),j<3?-77:77]:[133*Math.sin(angle),-133*Math.cos(angle)]
  })
  const text=(x,y,t,color,size=14,anchor='middle')=>`<text x="${x}" y="${y}" text-anchor="${anchor}" font-size="${size}" fill="${color}">${t}</text>`
  let svg='<svg viewBox="-252 -182 504 364" aria-label="State weights and complex phases">'
  if(grid){
    for(let k=0;k<3;k++){
      const x=(k-1)*166
      svg+=text(x,-145,'k = '+k,muted)+
        `<path d="M${x} -50 V50" stroke="#46607a" stroke-dasharray="3 5"/>`
    }
  }else{
    for(const radius of [72,133,148]){
      svg+=`<circle r="${radius}" fill="none" stroke="#284159" stroke-width=".8"/>`
    }
    for(let j=0;j<60;j++){
      const angle=j*6
      svg+=`<path d="M0 -148 V-${j%5===0?156:151}" transform="rotate(${angle})" stroke="#3a536a"/>`
    }
  }
  for(const [j,col] of [mint,amber].entries()){
    const pts=spots.slice(3*j,3*j+3).map(a=>a.join(',')).join(' ')
    if(!grid){
      svg+=`<polygon points="${pts}" fill="${col}" fill-opacity=".065" stroke="${col}" stroke-width="1.6"/>`
    }else svg+=`<polyline points="${pts}" stroke="${col}" stroke-opacity=".48"/>`
  }
  if(!grid){
    const core=trace.modes[i][0]
    svg+=`<circle r="49" fill="#0c1724" stroke="#2e4158" stroke-width="4"/>
      <circle r="49" fill="none" stroke="${blue}" stroke-width="4" transform="rotate(-90)" stroke-dasharray="${core*49*tau} 320"/>`
    svg+=text(0,-6,'CORE',muted,11)+text(0,16,percent(core),'#eaf2ff',17)
  }
  spots.forEach(([x,y],j)=>{
    const col=j<3?mint:amber,p=trace.weight[i][j]
    const angle=-Math.atan2(trace.imag[i][j],trace.real[i][j])
    const dx=Math.cos(angle)*20,dy=Math.sin(angle)*20
    svg+=`<g data-node="${j}" transform="translate(${x} ${y})"><title>${labels[j]} · ${percent(p)}</title>`
    if(j===selected)svg+='<circle r="32" fill="none" stroke="#cce5ff" stroke-dasharray="3 4"/>'
    svg+=`<circle r="27" stroke="${col}" fill="#0a1420" stroke-opacity=".75"/><circle r="${26*Math.sqrt(p)}" fill="${col}" fill-opacity=".8"/>`
    if(p>1e-26)svg+=`<path d="M0 0 L${dx} ${dy}" stroke="#fff" stroke-width="2.1" stroke-linecap="round"/>
      <circle r="2.8" fill="white" cx="${dx}" cy="${dy}"/>`
    else svg+='<circle r="2.3" fill="#55708c"/>'
    if(grid){
      svg+=text(0,53,labels[j]+'  '+percent(p),col,15)
    }else{
      const side=x< -1?-1:1,anchor=side<0?'end':'start'
      svg+=text(side*40,-3,labels[j],col,15,anchor)+text(side*40,16,percent(p),'#deebfa',14,anchor)
    }
    svg+='</g>'
  })
  $('Diagram').innerHTML=svg+'</svg>'
}
function graph(data,flip,mode,n){
  const a=flip?data.on:data.off,other=flip?data.off:data.on
  const steps=data.params.steps
  const labels=paths[mode],cols=colors[mode]
  const values=Array.from({length:steps+1},(_,j)=>{
    const i=4*j
    if(mode==='helicity')return [...a.helicity[i],other.helicity[i][0]]
    if(mode==='memory')return [a.modes[i][0],a.memory[j]]
    if(mode==='norm')return [Math.log10(a.norm[i])]
    return a[mode][i]
  })
  const {c,w,h}=setup($('Trace'))
  if(w<90||h<60)return
  const left=48,right=w-21,bottom=h-24
  const min=mode==='norm'?Math.floor(Math.min(...values.flat())):0
  const max=mode==='norm'?Math.ceil(Math.max(0,...values.flat())):1
  const X=i=>left+(right-left)*i/steps,Y=x=>bottom-(bottom-12)*(x-min)/(max-min)
  c.font='11px Consolas, monospace';c.lineWidth=1
  c.fillStyle='#16283b';c.fillRect(X(n)-3,8,6,bottom-8)
  const dy=h>132?4:2
  for(let j=0;j<=dy;j++){
    const v=min+(max-min)*j/dy
    c.fillStyle='#26384b';c.fillRect(left,Y(v),right-left,1)
    c.fillStyle=muted;c.textAlign='right'
    c.fillText(mode==='norm'?String(v):Math.round(100*v)+'%',left-9,Y(v)+4)
  }
  const gap=3*Math.ceil(steps/3/Math.max(1,Math.floor((right-left)/44)))
  c.textAlign='center'
  for(let j=0;j<=steps;j+=gap){
    if(steps-j>0&&X(steps)-X(j)<31)continue
    c.fillStyle='#253647';c.fillRect(X(j),10,1,bottom-10)
    c.fillStyle=muted;c.fillText(j,X(j),h-6)
  }
  if(steps%gap!==0)c.fillText(steps,X(steps),h-6)
  c.fillStyle='#d4e9fa';c.fillRect(X(n),5,1,bottom-1)
  for(let line=0;line<labels.length;line++){
    const control=mode==='helicity'&&line===2
    c.beginPath();c.lineWidth=control?1.35:1.85;c.strokeStyle=cols[line]
    if(control)c.setLineDash([5,4])
    values.forEach((row,i)=>c.lineTo(X(i),Y(row[line])))
    c.stroke();c.setLineDash([])
    const r=steps<40?2.4:1.35
    values.forEach((row,i)=>{
      if(control&&i!==n)return
      c.beginPath();c.arc(X(i),Y(row[line]),i===n?4.7:r,0,tau)
      c.fillStyle=cols[line];c.fill();c.strokeStyle='#0a131f';c.lineWidth=.85;c.stroke()
    })
  }
  $('Key').innerHTML=labels.map((s,j)=>{
    if(mode==='helicity'&&j===2)s=flip?'T+ flip off':'T+ flip on'
    return `<span><i style="background:${cols[j]}"></i>${s}</span>`
  }).join('')
  const p=a.modes[4*n],change=a.helicity[4*n][0]-other.helicity[4*n][0]
  const cap={
    helicity:['Both controls start from the same state. Dashed line shows the other T+ weight.',
      'T+ difference  '+(change*100).toFixed(2)+' pp'],
    corridor:['Corridor totals sum the two helicities. The distribution returns every three transfers.',
      'k = 0   '+percent(a.corridor[4*n][0])],
    modes:['550 nm · x = 1 · center measures the symmetric core. Both helicities contribute.',
      'A − B   '+(p[1]-p[2]).toFixed(5).replace(/^-0\.00000$/,'0.00000')],
    norm:['Vertical axis shows log₁₀ of the raw norm. Every three transfers multiply the norm by 0.111507.',
      '‖ψ‖   '+number(a.norm[4*n])],
    memory:['One-way average of core occupancy · half-life '+data.params.half_life+' transfers. No feedback.',
      'H   '+percent(a.memory[n])]
  }
  $('Caption').textContent=cap[mode][0]
  $('Compare').textContent=cap[mode][1]
}

// Trace out helicity by summing the two within-sector coherence matrices.
// Each coherent row uses the common full-state norm, including empty rows.
export function opticalInput(a,i){
  const re=a.real[i].map(v=>v/a.norm[i]),im=a.imag[i].map(v=>v/a.norm[i])
  const real=[0,0,0],imag=[0,0,0]
  for(const offset of [0,3]){
    for(let k=0;k<3;k++){
      const j=k+offset,l=(k+1)%3+offset
      real[k]+=2*(re[j]*re[l]+im[j]*im[l])
      imag[k]+=2*(im[j]*re[l]-re[j]*im[l])
    }
  }
  return {real,imag}
}
export function srgReplay({api,save,notice}){
  let data,defaults,step=3,stage=4,grid=false,mode='helicity'
  let showFields=false,renderer,marker,loadingColors=false
  let timer=0,seq=0,working=false,loading=false
  const root=document.getElementById('srg')
  const controls={launch:$('Launch'),sector:$('Sector'),steps:$('Steps'),half_life:$('Life')}
  const modeButtons=[...$('Modes').querySelectorAll('button')]
  const stageButtons=['Input','RPCO','Flip','TGMO','REFU'].map((s,i)=>{
    const b=document.createElement('button')
    b.innerHTML=`<span>${s}</span><b></b>`
    b.onclick=()=>{pause();stage=i;paint()}
    $('Stages').append(b)
    return b
  })
  function setControls(p){
    for(const [k,el] of Object.entries(controls))el.value=p[k]
  }
  function configure(spec){
    defaults=spec.defaults
    for(const k of ['launch','sector']){
      for(const name of spec.choices[k]){
        const text=k==='sector'?(name==='Positive'?'T+   Positive':'T−   Negative'):name.replace('120','120°')
        controls[k].add(new Option(text,name))
      }
    }
    labels.forEach((s,j)=>$('Node').add(new Option('State '+s,j)))
    setControls(defaults)
    document.querySelector('[data-tab=srg]').disabled=false
  }
  function busy(on){
    working=on;$('Save').disabled=working||loading||!data
  }
  function pause(){
    clearInterval(timer);timer=0;$('Play').textContent='▶'
  }
  function paint(){
    if(root.hidden||!data)return
    const flip=$('Flip').checked,a=flip?data.on:data.off
    const n=data.params.steps
    const s=step?stage:0,i=step?4*(step-1)+s:0,j=+$('Node').value
    $('Dual').classList.toggle('on',!grid&&!showFields);$('Grid').classList.toggle('on',grid&&!showFields)
    $('Fields').classList.toggle('on',showFields)
    $('Index').max=n;$('Index').value=step
    $('Step').textContent='Step '+step+' / '+n
    $('Back').disabled=step===0;$('Next').disabled=step===n
    $('Third').disabled=3*(Math.floor(step/3)+1)>n
    $('Frame').textContent='n = '+step+'   ·   '+(step?data.stages[s]:'Initial')
    $('Beta').textContent=flip?'β = 0.244π':'β = 0'
    stageButtons.forEach((b,k)=>{
      b.disabled=!step
      b.classList.toggle('on',s===k)
      b.lastElementChild.textContent=step?number(a.norm[4*(step-1)+k]):k===0?'1':'—'
    })
    $('Explain').textContent=!step?'Initial amplitudes. Step forward to inspect the operators.':
      s===2&&!flip?'The flip is disabled. Both helicities pass through this stage unchanged.':explain[s]
    $('Diagram').hidden=showFields
    $('Screens').hidden=!showFields
    if(showFields){
      const input=opticalInput(a,i),[ya,yb]=marker.luminance(input)
      renderer(input,1)
      $('YA').textContent='Y '+ya.toFixed(5)
      $('YB').textContent='Y '+yb.toFixed(5)
      $('YDiff').textContent='ΔY '+(ya-yb).toFixed(5).replace(/^-0\.00000$/,'0.00000')
    }else drawDiagram(a,i,grid,j)
    const re=a.real[i][j],im=a.imag[i][j]
    // Compare magnitude with the state norm, since late steps have tiny raw components.
    const zero=a.weight[i][j]<1e-26
    const component=x=>Math.abs(x)<1e-13*a.norm[i]?'0':number(x)
    $('Raw').textContent=zero?'ψ ≈ 0':'ψ = '+component(re)+(im< -1e-13*a.norm[i]?' − ':' + ')+component(Math.abs(im))+'i'
    $('Arg').textContent=zero?'Phase —':'Phase '+(Math.atan2(im,re)*360/tau).toFixed(1)+'°'
    $('Norm').textContent='‖ψ‖ '+number(a.norm[i])
    $('Meters').innerHTML=meters('Helicity',['T+','T−'],a.helicity[i],colors.helicity,'H')+
      meters('Corridor totals',['k = 0','k = 1','k = 2'],a.corridor[i],colors.corridor,'K')+
      meters('Optical modes · 550 nm',['Center','Face A','Face B'],a.modes[i],colors.modes,'M')
    modeButtons.forEach(b=>b.classList.toggle('on',b.dataset.sg===mode))
    graph(data,flip,mode,step)
  }
  function go(n){
    if(!data)return
    stage=4;step=Math.max(0,Math.min(n,data.params.steps));paint()
  }
  function status(msg){
    $('Status').hidden=!msg;$('Status').textContent=msg
  }
  function restore(pair){
    ++seq;pause();loading=false;data=pair
    setControls(pair.params)
    $('Flip').checked=true;grid=showFields=false;mode='helicity';$('Node').value='0'
    status('');busy(working);go(3)
  }
  async function calculate(){
    pause()
    if(!$('Settings').reportValidity()){
      if(data)setControls(data.params)
      return
    }
    const generation=++seq
    const p=Object.fromEntries(Object.entries(controls).map(([k,el])=>[k,el.value]))
    loading=true;busy(working);status('Computing both controls…')
    try{
      const next=await api('api/srg',p)
      if(generation!==seq)return
      data=next;status('');go(step)
    }catch(e){
      if(generation!==seq)return
      if(data){setControls(data.params);status('');notice(e.message)}
      else status(e.message+' · Use Reset to try again.')
    }finally{
      if(generation===seq){loading=false;busy(working)}
    }
  }
  function open(){
    if(data)paint()
    else if(!loading)calculate()
  }
  $('Reset').onclick=()=>{
    step=3;mode='helicity';grid=showFields=false;$('Flip').checked=true
    $('Node').value='0';$('Speed').value='2'
    setControls(defaults);calculate()
  }
  $('Settings').onsubmit=e=>{e.preventDefault();calculate()}
  $('Settings').onchange=e=>{
    if(e.target===$('Life'))mode='memory'
    calculate()
  }
  $('Flip').onchange=()=>{pause();paint()}
  $('Dual').onclick=()=>{grid=showFields=false;paint()}
  $('Grid').onclick=()=>{grid=true;showFields=false;paint()}
  $('Fields').onclick=async()=>{
    if(loadingColors)return
    if(!renderer){
      loadingColors=true;$('Fields').textContent='Loading…'
      try{
        const info=await api('api/optics')
        renderer=screen(info,$('A'),$('B'));marker=detector(info,1)
      }finally{loadingColors=false;$('Fields').textContent='Color fields'}
    }
    showFields=true;mode='modes';paint()
  }
  $('Diagram').onclick=e=>{
    const node=e.target.closest('[data-node]')
    if(node){$('Node').value=node.dataset.node;paint()}
  }
  $('Node').onchange=paint
  for(const b of modeButtons)b.onclick=()=>{mode=b.dataset.sg;paint()}
  $('Index').oninput=()=>{pause();go(+$('Index').value)}
  $('Trace').onpointerdown=e=>{
    if(!data)return
    pause();go(Math.round((e.offsetX-48)/($('Trace').clientWidth-69)*data.params.steps))
  }
  $('Back').onclick=()=>{pause();go(step-1)}
  $('Next').onclick=()=>{pause();go(step+1)}
  $('Third').onclick=()=>{pause();go(3*(Math.floor(step/3)+1))}
  function play(){
    if(!data||loading)return
    if(step===data.params.steps)go(0)
    $('Play').textContent='Ⅱ'
    timer=setInterval(()=>{go(step+1);if(step>=data.params.steps)pause()},1000/+$('Speed').value)
  }
  $('Play').onclick=()=>timer?pause():play()
  $('Speed').onchange=()=>{if(timer){pause();play()}}
  $('Save').onclick=()=>{if(!loading&&data){pause();save(data.params)}}
  $('Method').onclick=()=>{pause();$('Help').showModal()}
  $('Close').onclick=()=>$('Help').close()
  new ResizeObserver(()=>{if(data&&!root.hidden)graph(data,$('Flip').checked,mode,step)}).observe($('Trace'))
  return {open,pause,busy,configure,restore}
}
