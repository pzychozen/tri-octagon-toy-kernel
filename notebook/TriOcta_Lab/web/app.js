import {draw,plot,palette} from "./scene.js"
import {observers} from "./observers.js"
import {srgReplay} from "./srg.js"
import {waterLab} from "./water.js"
import {simsLab} from "./sims.js"
import {flowLab} from "./flow.js"
import {timeLab} from "./time-lab.js"
const $=s=>document.getElementById(s), all=s=>[...document.querySelectorAll(s)]
const esc=v=>String(v??'').replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const num=(x,p=3)=>x==null?'—':(Math.abs(x)>9999||Math.abs(x)>0&&Math.abs(x)<.001)?x.toExponential(2):x.toFixed(p)
let init,tools,runs=[],run=null,shown='',index=0,scan='alignment',selected='',job='',toastTimer,playing=false,previous=0
const camera={az:-.99,el:.52,zoom:1}
const state={...camera,scale:.84,inner:true,outer:true,arrows:true,view:'shell'}
const muted=new Set()
const flow=flowLab({api,notice,current:()=>({run,shown,index})})
const recursive=timeLab({notice,openLocks:B=>{flow.setLockB(B);tab('flow','locks')}})
const sims=simsLab({api,notice,scan:()=>{selectScan('sims_ensemble');tab('scan')},
  openFlow:s=>{flow.attach(s);tab('flow')},
  load:p=>{controls(p);dirty();tab('observe');notice('SIMS settings copied. Run model to apply them.')}})
const srg=srgReplay({api,notice,save:p=>start('srg',p)})
const water=waterLab({api,notice,save:p=>start('water',p),current:()=>({run,shown,index}),
  inspect:id=>{selected=id;tab('archive')},locate:n=>{seek(n);tab('observe')}})
const obs=observers({api,notice,seek,index:()=>index,tab,mesh:()=>init.mesh,scan:()=>{
  selectScan('persistence');tab('scan')
}})
const labels={
  launch:'Corridor start',sector:'Initial helicity',half_life:'Half-life (steps)',
  source:'Saved shared state',offsets:'Horizontal offsets x',stride:'Sample stride',threshold:'Contrast threshold',
  seed:'Seed',g:'Coupling g',eps:'Update ε',lambda_phase:'Phase λ',steps:'Steps',dt:'Time step',initial:'Initial Ω',
  k_mode:'Triplet',k_alpha:'Soft α',k3_scale:'k₃ scale',lambda_vp:'λ VP',gamma:'Decay γ',theta_lock:'Lock θ (rad)',
  z_alpha:'Macro α',z_beta:'Chiral β',d24_steps:'Sectors',phi_step_per_iter:'Sector step',omega_noise_sigma:'Ω noise σ',
  noise_sigma:'Readout σ',w_kappa:'κ weight',z_key:'Velocity Z',gap_width_deg:'Half-width (°)',n_sectors:'Gate sectors',
  gap_center0:'Gate A (°)',gap_center1:'Gate B (°)',gap_center2:'Gate C (°)',require_coherence:'Require coherence',
  coherence_min:'Min |S|',emission_mode:'Gate mode',slip_tol:'Slip tolerance',rsb:'Run RSB',rsb_link:'Link RSB to J',
  alpha:'RSB α',rsb_seed:'RSB seed',rsb_steps:'RSB steps',kappa_L:'κ L',kappa_S:'κ S',mu:'Free μ',rsb_gamma:'Free γ',eta:'η',
  adaptive_alpha:'Adaptive α',lam:'Phase λ',k3:'k₃ scale',seeds:'Seeds',seed_lo:'First seed',seed_hi:'Last seed (inclusive)',
  n_steps:'Steps',include_off:'Include coherence off',lf_eta:'LF η (log only)',spawn_external:'Launch external probes'
}
const groups=[['Initial state & wells',6,10],['Corridor & blending',10,17],['Noise & velocity',17,21],['Emission gates',21,30],['Spectral branching',30,100]]
const choices=[
 ['Dominance & stability',['alignment','explore','random','wide','edge','plasticity','sims_ensemble','chirality','theta']],
 ['Observations',['persistence','srg','water']],
 ['Emissions & geometry',['emission','patch39','unified','suite','sims','ic','corridors','long','noise','spike','side','sanity']],
 ['Spectral branching',['rsb_phase','rsb_grid']],
 ['Figure sets',['fig_standard','fig_chiral','fig_eigen','fig_entropy','fig_bands','fig_waterfall']],
 ['Verification',['golden']],
 ['Desktop windows',['classic','torus','classic_live','classic_lab']]
]
const measures={
 'Dominance':[['delta','Δ',palette[3]],['dot_vec_macro','Macro',palette[1]],['dot_vec_chiral','Chiral',palette[0]]],
 'Alignment':[['dot_vec_macro','vm',palette[2]],['dot_chiral_macro','cm',palette[1]],['dot_vec_chiral','vc',palette[0]]],
 'Chirality J':[['J_eff','J',palette[0]],['J_eff_obs','Observed',palette[1]]],
 'Norm κ':[['kappa','κ',palette[0]],['kappa_obs','Observed',palette[1]]],
 'Height z':[['z','z',palette[0]],['z_obs','Observed',palette[1]]],
 'Z components':[[0,'X'],[1,'Y'],[2,'Z']].map(([j,t])=>['Z_vec'+j,t,palette[j]]),
 'Phase':[[0,'A'],[1,'B'],[2,'C']].map(([j,t])=>['arg'+j,t,palette[j]]),
 'Amplitude':[[0,'A'],[1,'B'],[2,'C']].map(([j,t])=>['mag'+j,t,palette[j]]),
 'Coherence':[['coherence','|S|',palette[0]]],
 'Turning':[['turn','Radians',palette[0]]], 'Recursive velocity':[['v_rec','v rec',palette[1]]],
 'Emission mask':[['emission','A=1  B=2  C=4',palette[0]]], 'Slips':[['slip','±120°',palette[1]]],
 'Ray distance':[['ray_deg','Degrees',palette[2]]], 'Identity':[['identity_state','ID',palette[1]],['cycle_stage','Stage',palette[0]]]
}
function notice(msg){
  if(!$('labClosed').hidden)return
  $('notice').textContent=msg;$('notice').hidden=false
  clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('notice').hidden=true,6500)
}
async function api(url,data,retry=true){
  try{
    const r=await fetch('/'+url,data?{method:'POST',headers:{'Content-Type':'application/json','X-Lab':init.token},body:JSON.stringify(data)}:{})
    if(!r.ok){let error;try{error=(await r.json()).error}catch{}throw Error(error||r.statusText)}
    if(url==='api/probe')return await r.arrayBuffer()
    return await r.json()
  }catch(e){
    if(retry&&e.name==='AbortError'&&(!data||url==='api/srg'))return api(url,data,false)
    throw e
  }
}
window.addEventListener("unhandledrejection",event=>notice(event.reason.message))
let returnModule
function showReturn(){
  import('./return.js').then(m=>{
    if($('returnLab').hidden)return
    returnModule=m
    m.open({mesh:init.mesh,run,index,shown,notice,api,tab})
  }).catch(err=>notice('Torus return • '+err.message))
}
let focusModule
function showFocus(){
  import('./focus.js').then(m=>{
    if($('focus').hidden)return
    focusModule=m
    m.open({mesh:init.mesh,run,index,shown})
  }).catch(err=>notice('Torus focus • '+err.message))
}
let atlasModule,solidsModule
function tab(name,flowView,link){
  if(!$('labClosed').hidden)return
  if(name!=='solids'){
    solidsModule?.pause()
    if(location.hash==='#solids')history.replaceState(null,'',location.pathname+location.search)
  }
  if(name!=='returnLab')returnModule?.pause()
  if(name!=='focus')focusModule?.pause()
  if(name!=='atlas')atlasModule?.pause()
  if(name!=='observe')pause()
  if(name!=='observations')obs.pause()
  if(name!=='srg')srg.pause()
  if(name!=='water')water.pause()
  if(name!=='flow')flow.pause()
  if(name!=='timeLab')recursive.pause()
  all('main').forEach(el=>el.hidden=el.id!==name)
  all('[data-tab]').forEach(b=>b.classList.toggle('on',b.dataset.tab===name))
  const active=document.querySelector('nav button.on')
  if(active&&active.parentElement.scrollWidth>active.parentElement.clientWidth){
    const nav=active.parentElement
    nav.scrollLeft+=active.getBoundingClientRect().left-nav.getBoundingClientRect().left-(nav.clientWidth-active.offsetWidth)/2
  }
  if(name==='archive')library()
  if(name==='observe')render()
  if(name==='solids' && init)import('./solids.js').then(mod=>{
    solidsModule=mod
    if(!$('solids').hidden)mod.open(init.mesh)
  }).catch(err=>notice('Solids • '+err.message))
  if(name==='returnLab')showReturn()
  if(name==='focus')showFocus()
  if(name==='observations')obs.open(shown,run,flowView,link)
  if(name==='srg')srg.open()
  if(name==='water')water.open()
  if(name==='sims')sims.open()
  if(name==='flow')flow.open(flowView)
  if(name==='timeLab')recursive.open()
  if(name==='atlas')import('./atlas.js').then(mod=>{
    atlasModule=mod
    if(!$('atlas').hidden)mod.open(flowView)
  }).catch(err=>notice('Math atlas • '+err.message))
}
all('[data-tab]').forEach(b=>b.onclick=()=>tab(b.dataset.tab))
$('stackJump').onclick=()=>{
  history.replaceState(null,'','#stack')
  tab('returnLab')
}
$('cubeJump').onclick=()=>tab('observations','cube')
$('solidsJump').onclick=()=>tab('solids')
$('rtOrdering').onclick=()=>tab('observations','order')
$('rtAveraging').onclick=()=>tab('observations','averaging')
$('flAttractors').onclick=()=>{
  const {A,B}=flow.lockParams()
  if(A<1.000001||A>4.999999||B<0||B>12)return notice('Iteration uses 1 < A < 5 and 0 ≤ B ≤ 12. Choose a point in that range.')
  tab('observations','attractors',{A,B})
}
function inputs(key,values,keys=Object.keys(values)){
  return '<div class="fields">'+keys.map(k=>{
    const d=tools[key].defaults[k],val=values[k],options=tools[key].choices[k]
    let label=labels[k]||k.replaceAll('_',' ')
    if(k==='source'){
      const sources=runs.filter(r=>r.key==='live'&&r.status==='complete')
      const id=val==='latest'?shown:val
      return '<label class="list">'+label+'<select name="source" required>'+
        (!sources.some(r=>r.id===id)?'<option value="">Choose an available trajectory</option>':'')+
        sources.map(r=>'<option value="'+r.id+'" '+(id===r.id?'selected':'')+'>'+esc(r.created.replace('T',' '))+' · seed '+r.params.seed+' · g '+r.params.g+' · λ '+r.params.lambda_phase+'</option>').join('')+'</select></label>'
    }
    if(key==='theta'&&k==='alpha')label='Soft α'
    if(key==='rsb_grid'&&k==='gamma')label='RSB γ'
    if(typeof d==='boolean')return `<label class="check"><input name="${k}" type="checkbox" ${val?'checked':''}>${label}</label>`
    const list=Array.isArray(d)
    const control=options?`<select name="${k}">${options.map(x=>`<option ${val===x?'selected':''}>${x}</option>`).join('')}</select>`:
      `<input name="${k}" type="${list?'text':'number'}" step="any" value="${esc(list?val.join(', '):val)}" ${list&&!d.length?'':'required'}>`
    return `<label class="${list?'list':''}" title="${k}">${label}${control}</label>`
  }).join('')+'</div>'
}
function read(key){
  const form=$(key==='live'?'liveFields':'scanFields')
  if(!form.reportValidity())return null
  return Object.fromEntries(Object.entries(tools[key].defaults).map(([k,d])=>{
    const el=form.elements.namedItem(k)
    return [k,typeof d==="boolean"?el.checked:el.value]
  }))
}
function controls(values){
  const keys=Object.keys(values)
  $('liveFields').innerHTML='<h3>Run settings</h3>'+inputs('live',values,keys.slice(0,6))+
    groups.map(([name,a,b])=>`<details><summary>${name}</summary>${inputs('live',values,keys.slice(a,b))}</details>`).join('')
  coupling()
}
function coupling(){
  const el=$('liveFields').elements
  el.mu.disabled=el.rsb_gamma.disabled=el.rsb_link.checked
}
function dirty(){
  $('dirty').textContent='Run to apply settings'
  $('presets').value='custom';coupling()
}
$('liveFields').oninput=dirty
$('liveFields').onsubmit=e=>{e.preventDefault();$('start').click()}
const presets=[[.6625,0],[.6625,.02],[.66,0],[.66,.02],[.665,0],[.665,.02],[.6675,0],[.6675,.02]]
function configure(){
  srg.configure(tools.srg)
  water.configure(tools.water)
  sims.configure(tools.sims_ensemble)
  $('presets').innerHTML=presets.map(([g,l],j)=>`<option value="${j}">Seed 24 · ${g} · λ ${l}</option>`).join('')+
    '<option value="base">TORMENT defaults</option><option value="custom" disabled>Custom settings</option>'
  $('presets').onchange=()=>{
    let p={...tools.live.defaults}
    if($('presets').value==='base')Object.assign(p,{g:.2,eps:.05,lambda_phase:.001,dt:.1})
    else {const [g,lambda_phase]=presets[+$('presets').value];Object.assign(p,{g,lambda_phase})}
    controls(p);$('dirty').textContent='Run to apply settings'
  }
  $('reset').onclick=()=>{$('presets').value='0';$('presets').onchange()}
  controls(tools.live.defaults)
  $('choices').innerHTML=choices.map(([title,keys])=>`<h3>${title}</h3>`+keys.filter(k=>tools[k]).map(k=>`<button data-scan="${k}" class="item">${tools[k].title}</button>`).join('')).join('')
  all('[data-scan]').forEach(b=>b.onclick=()=>selectScan(b.dataset.scan))
  $('measure').innerHTML=Object.keys(measures).map(m=>`<option>${m}</option>`).join('')
  $('measure').onchange=()=>{muted.clear();legend();render()}
  selectScan(scan);legend()
}
function selectScan(key,values=tools[key].defaults){
  scan=key
  all('[data-scan]').forEach(b=>b.classList.toggle('on',b.dataset.scan===key))
  $('scanIntro').innerHTML=`<h1>${tools[key].title}</h1><p>${tools[key].about}</p>`+
    (Object.keys(values).length?'<h3>Parameters</h3>':'')
  $('scanFields').innerHTML=inputs(key,values)
  if(tools.sims_ensemble&&['plasticity','sims','sims_ensemble'].includes(key)){
    const button=document.createElement('button')
    button.className='plain';button.textContent='Open SIMS study ↗';button.onclick=()=>tab('sims')
    $('scanIntro').querySelector('p').append(button)
  }
  $('estimate').textContent=Object.values(values).some(Array.isArray)?'Separate list values with commas or spaces.':''
  if(key==='persistence')$('estimate').textContent='Recorded Ω only. Enter up to 24 offsets from −2.6 to 2.6. Stride 1 uses every finite sample.'
  $('submitScan').textContent=key.startsWith('classic')||key==='torus'?'Open window ↗':key.startsWith('fig_')?'▶  Generate figures':'▶  Start scan'
  $('scanIntro').parentElement.scrollTop=0;recent()
}
$('scanReset').onclick=()=>selectScan(scan)
$('scanFields').onsubmit=e=>{e.preventDefault();$('submitScan').click()}
function legend(){
  const lines=measures[$('measure').value]
  $('legend').innerHTML=lines.map(([k,label,color])=>`<button data-trace="${k}" class="${muted.has(k)?'off':''}"><i style="background:${color}"></i>${label}</button>`).join('')
  all('[data-trace]').forEach(b=>b.onclick=()=>{
    const key=b.dataset.trace
    if(muted.has(key))muted.delete(key)
    else if(muted.size<lines.length-1)muted.add(key)
    legend();render()
  })
}
function row(name,val){return `<div class="row"><span>${name}</span><b>${val}</b></div>`}
function dials(s,i){
  return [0,1,2].map(j=>{
    const a=s["arg"+j][i],color=palette[j]
    return `<div><svg viewBox="0 0 50 50"><circle cx="25" cy="25" r="20" stroke="#334456" fill="#0b131e"/>
    <path d="M5 25H45M25 5V45" stroke="#233448"/><g transform="rotate(${-a*180/Math.PI} 25 25)" fill="${color}">
    <path d="M25 25H43" stroke="${color}" stroke-width="2"/><circle cx="43" cy="25" r="3.2"/></g></svg>
    <span style="color:${color}">${'ABC'[j]} ${Math.round(a*180/Math.PI)}°</span></div>`
  }).join('')
}
function render(){
  if(!run||$('observe').hidden)return
  const {series:s,summary:q,params:p,rsb}=run,i=index,d=s.delta[i],m=q.macro_minus_chiral_mean
  $('time').value=i;$('clock').textContent='t '+num(s.t[i],2)
  $('step').textContent='#'+i
  $('spacelabel').textContent=state.view==='spec'?(rsb?'SPECTRAL ENERGY    '+rsb.label:'RSB unavailable'):
    'SEED '+p.seed+'   g '+p.g+'   ε '+p.eps+'   λ '+p.lambda_phase+'\n'+(s.t.length<p.steps?'FINITE PREFIX':'FULL RUN')+'   '+s.t.length.toLocaleString()+' samples'
  const color=d>0?palette[1]:d<0?palette[0]:palette[4]
  const channels=['A','B','C'].filter((_,j)=>s.emission[i]&(1<<j)).join(' · ')
  $('readouts').innerHTML=`<section><h3>Phase triad</h3><div class="dialrow">${dials(s,i)}</div>
    ${row("Coherence |S|",num(s.coherence[i]))}<div class="meter"><div style="width:${100*s.coherence[i]}%"></div></div>
    ${row("Collective Φ",num(s.phase[i]*180/Math.PI,1)+'°')}${row("Gate",channels||'—')}</section>
    <section><h3>Dominance Δ</h3><div class="reading" style="color:${color}">${d>0?'+':''}${num(d)}</div>
    ${row("Macro · vector",num(s.dot_vec_macro[i]))}${row("Chiral · vector",num(s.dot_vec_chiral[i]))}
    ${row("Run mean",num(m))}</section>
    <section><h3>Readouts</h3>${row("Chirality J",num(s.J_eff[i]))}${row("Norm κ",num(s.kappa[i]))}
    ${row("Height z",num(s.z[i]))}${row("Velocity",num(s.v_rec[i]))}${row("Sector · ID",s.phi_index[i]+" · "+s.identity_state[i])}</section>
    <section><h3>Run totals</h3>${row("Emission steps",q.events)}${row("Three channels",q.sync3)}${row("Slips · J flips",q.slips+' · '+q.sign_flips)}</section>
    ${rsb?`<section><h3>RSB · seed ${p.rsb_seed}</h3>${p.rsb_link?row('J samples',(rsb.j_samples??s.t.length)+' / '+s.t.length):''}${row('Regime',esc(rsb.label))}${row('Final entropy',num(rsb.entropy.at(-1)))}${row('Final band',rsb.band.at(-1))}${row('Effective α',num(rsb.alpha))}${row('μ · γ',num(rsb.mu)+' · '+num(rsb.gamma))}</section>`:run.rsb_error?`<section>RSB · ${esc(run.rsb_error)}</section>`:''}`
  draw($('space'),init.mesh,run,i,state)
  plot($('trace'),s,measures[$('measure').value],muted,index)
}
function view(v){
  state.view=v
  all('[data-view]').forEach(b=>b.classList.toggle('on',b.dataset.view===v))
  $('shellOptions').hidden=v!=='shell';$('viewNote').hidden=v==='shell'
  $('viewNote').textContent=({torus:"A · B · C    /    TriOcta v4.0 torus with the last 250 samples",trail:"Mint   Z vector      ·      Amber   Macro      ·      Blue   Chiral      /      Last 300 samples",spec:"Rows 0–11 are spectral bands. Brightness is relative to each step’s peak energy."})[v]||''
  $('home').hidden=$('gesture').hidden=v==='spec'
  render()
}
all('[data-view]').forEach(b=>b.onclick=()=>view(b.dataset.view))
for(const name of ['outer','inner','arrows'])$(name).onchange=()=>{
  if(!$('outer').checked&&!$('inner').checked)$(name).checked=true
  state[name]=$(name).checked;render()
}
$('scale').oninput=()=>{state.scale=+$('scale').value;$('scaleLabel').value=state.scale.toFixed(2);render()}
$('home').onclick=()=>{Object.assign(state,camera);render()}
const space=$('space')
space.onpointerdown=e=>{space.setPointerCapture(e.pointerId)}
space.onpointermove=e=>{
  if(!space.hasPointerCapture(e.pointerId))return
  state.az+=e.movementX*.009;state.el=Math.min(1.56,Math.max(-1.56,state.el+e.movementY*.009));render()
}
space.onwheel=e=>{e.preventDefault();state.zoom=Math.max(.35,Math.min(3,state.zoom*Math.exp(-e.deltaY*.001)));render()}
function seek(to){if(!run)return;index=Math.max(0,Math.min(+ $('time').max,Math.round(to)));render()}
$('time').oninput=()=>{pause();seek(+$('time').value)}
$('back').onclick=()=>{pause();seek(index-1)};$('next').onclick=()=>{pause();seek(index+1)}
$('trace').onpointerdown=e=>{pause();seek((e.offsetX-56)/($('trace').clientWidth-72)*+$('time').max)}
function pause(){playing=false;$('play').textContent='▶'}
function animate(t){
  if(!playing)return
  const rate=+$('speed').value,steps=Math.floor((t-previous)*rate/1000)
  if(steps>0){previous+=steps*1000/rate;seek(index+steps)}
  if(index>=+$('time').max)pause()
  else requestAnimationFrame(animate)
}
$('play').onclick=()=>{
  if(!run||playing)return pause()
  if(index>=+$('time').max)seek(0)
  $('play').textContent='Ⅱ';previous=performance.now();playing=true;requestAnimationFrame(animate)
}
const spaceObserver=new ResizeObserver(render)
spaceObserver.observe(space)

function card(r){
  const p=r.params
  const extra=r.key==='live'?` · g ${p.g} · λ ${p.lambda_phase}`:r.key==='srg'?' · '+p.launch+' · '+p.sector:r.key==='water'?' · '+p.preset+' · '+p.seed:''
  return `<button data-id="${r.id}" class="item ${selected===r.id?'on':''}">${esc(r.title)}${esc(extra)}
    <small>${esc(r.created.replace('T',' '))} · <span class="${r.status}">${r.status}</span></small></button>`
}
function recent(){
  const list=runs.filter(r=>r.key===scan).slice(0,4)
  $('recent').innerHTML=list.length?'<h3>Recent runs</h3><div class="menu">'+list.map(card).join('')+'</div>':''
}
function refresh(list){
  water.refresh(list)
  sims.refresh(list)
  runs=list;$('runCount').textContent=list.length
  $('saved').innerHTML=list.map(card).join('')||'<p>No runs yet</p>'
  recent()
}
function link(path,rid){return path.split('/').map(encodeURIComponent).join('/')}
async function alignmentRows(id,files){
  const [header,...rows]=await api('preview/'+id+'/summary.csv')
  if(selected!==id||!header||!rows.length)return
  const records=rows.map(row=>Object.fromEntries(header.map((name,i)=>[name,row[i]])))
  const panel=$('cases')
  panel.innerHTML='<h3>Mean dominance by run</h3><div class="table"><table class="compare"><thead><tr>'+
    '<th>Seed</th><th>g</th><th>ε</th><th>λ</th><th>Samples</th><th>Mean Δ</th><th>Alignment</th><th>Settings</th></tr></thead><tbody>'+
    records.map((row,i)=>{
      const delta=Number(row.macro_minus_chiral_mean)
      const count=Number(row.finite_last_step)+1
      const graph=files.find(f=>f.startsWith(row.source+'/seed'+row.seed+'_')&&f.endsWith('_alignment.png'))
      return '<tr>'+[row.seed,row.g,row.eps,row.lam].map(x=>'<td>'+esc(x)+'</td>').join('')+
        '<td>'+count+' / '+esc(row.steps)+'</td><td style="color:'+(delta<0?palette[0]:palette[1])+'">'+(delta>0?'+':'')+num(delta,4)+'</td>'+
        '<td>'+(graph?'<button class="plain" data-file="'+esc(graph)+'">Plot</button>':'—')+'</td>'+
        '<td>'+(+row.steps<=50000&&+row.steps>=2?'<button class="plain" data-case="'+i+'">Load ↗</button>':'—')+'</td></tr>'
    }).join('')+'</tbody></table></div><p>'+(records.length===100?'Showing up to 100 runs. ':'')+'Load copies the inputs to the Observatory. Choose Run model to record a trajectory.</p>'
  all('[data-case]').forEach(b=>b.onclick=()=>{
    const row=records[+b.dataset.case]
    const p={...tools.live.defaults,lambda_phase:+row.lam,phi_step_per_iter:+row.phi_step}
    for(const k of ['seed','g','eps','steps','dt','z_alpha','z_beta'])p[k]=+row[k]
    pause();controls(p);dirty();tab('observe')
  })
}
async function persistenceRows(r){
  const [header,...rows]=await api('preview/'+r.id+'/summary.csv')
  if(selected!==r.id||!header||!rows.length)return
  const p=r.params,counts=rows.map(row=>Object.fromEntries(header.map((k,i)=>[k,+row[i]])))
  $('cases').innerHTML='<h3>Sign of A − B relative to the chiral projection</h3>'+
    '<p>'+counts[0].eligible+' above threshold '+p.threshold+' · '+counts[0].weak_reference+' weak · '+counts[0].undefined+' undefined. Open the first broadband reversal or the strongest brightness difference in the sampled run.</p>'+
    '<div class="table"><table class="compare"><thead><tr><th>x</th><th>Same at 550 nm</th><th>Same in Y</th><th>Flipped in Y</th><th>Faded in Y</th><th>Sample</th></tr></thead><tbody>'+
    counts.map((c,i)=>'<tr><td>'+c.offset+'</td><td>'+c.mono_same+'</td><td>'+c.Y_same+'</td><td>'+c.Y_flipped+'</td><td>'+c.Y_faded+'</td><td>'+
      (c.Y_flipped?'<button class="plain" data-flip="'+i+'">First flip</button>':'')+
      '<button class="plain" data-bright="'+i+'">Peak |ΔY|</button></td></tr>').join('')+'</tbody></table></div>'
  all('[data-flip],[data-bright]').forEach(b=>b.onclick=async()=>{
    const {flip,bright}=b.dataset
    if(shown!==p.source)await loadRun(p.source)
    if(selected===r.id)await obs.inspect(shown,run,counts[+(flip??bright)].offset,p,flip!=null)
  })
}
async function preview(rid,path){
  const section=$('preview'),relative=rid+'/'+link(path)
  section.innerHTML=`<h3>${esc(path)}</h3>`
  if(path.endsWith('.png'))section.innerHTML+=`<img src="/files/${relative}" alt="Scan plot">`
  else{
    const data=await api('preview/'+relative)
    if(selected!==rid)return
    const html=data.map((r,i)=>{
      const tag=i?'td':'th'
      return '<tr>'+r.map(v=>`<${tag}>${esc(v)}</${tag}>`).join('')+'</tr>'
    }).join('')
    section.innerHTML+=(data.length>=101?'<small>First 100 rows</small>':'')+`<div class="table"><table>${html}</table></div>`
  }
}
async function details(id){
  selected=id
  const r=await api('job/'+id)
  if(id!==selected)return
  all('#saved [data-id]').forEach(b=>b.classList.toggle('on',b.dataset.id===id))
  const ready=r.status==='complete'&&r.key==='live'
  const isSims=r.status==='complete'&&r.key==='sims_ensemble'&&r.files.includes('sims.json')
  const isWater=r.status==='complete'&&r.key==='water'&&r.files.includes('angles.npy')
  const hasPair=r.status==='complete'&&r.key==='srg'&&r.files.includes('srg.json')
  const files=r.files.filter(f=>!f.startsWith('golden/'))
  const html=files.map(f=>`<div class="linkrow"><a href="/save/${id}/${link(f)}" download>↓ ${esc(f)}</a>
    ${/\.(csv|png)$/.test(f)?`<button data-file="${esc(f)}" class="plain">Preview</button>`:''}</div>`).join('')
  $('detail').innerHTML=`<h1>${esc(r.title)}</h1><p>${esc(r.created.replace('T',' '))} &nbsp; <span class="tag ${r.status}">${r.status}</span></p>
    <div class="submitrow">${ready?'<button class="primary" id="replay">Open trajectory</button>':''}
    ${hasPair?'<button class="primary" id="sgReopen">Open SRG replay</button>':''}
    ${isSims?'<button class="primary" id="smReopen">Open SIMS ensemble</button>':''}
    ${isWater?'<button class="primary" id="wtReopen">Open water pair</button>':''}
    <button id="reuse">Reuse inputs</button><button id="openDir">Open folder ↗</button></div>
    <details><summary>Run settings</summary><pre>${esc(JSON.stringify(r.params,null,2))}</pre></details>
    <div id="cases"></div><div id="preview"></div>
    <h3>Run log</h3><pre id="log">${esc(r.log||'Starting…')}</pre>
    <h3>Output files</h3><div id="files">${html||'<small>Files will appear after the job ends.</small>'}</div>`
  $('openDir').onclick=()=>api('api/folder',{id})
  $('reuse').onclick=()=>{
    if(r.key==='live'){controls(r.params);dirty();tab('observe')}
    else{selectScan(r.key,r.params);tab('scan')}
  }
  if(ready)$('replay').onclick=async()=>{await loadRun(id);tab('observe')}
  if(isSims)$('smReopen').onclick=()=>{sims.select(id);tab('sims')}
  if(isWater)$('wtReopen').onclick=()=>{water.select(id);tab('water')}
  if(hasPair)$('sgReopen').onclick=async()=>{
    const pair=await api('files/'+id+'/srg.json')
    if(selected===id){srg.restore(pair);tab('srg')}
  }
  const comparison=r.key==='alignment'&&files.includes('summary.csv')&&r.status==='complete'
  if(comparison)await alignmentRows(id,files)
  if(r.key==='persistence'&&files.includes('summary.csv')&&r.status==='complete')await persistenceRows(r)
  if(selected!==id)return
  all('[data-file]').forEach(b=>b.onclick=async()=>{await preview(id,b.dataset.file);$('preview').scrollIntoView({block:'nearest'})})
  $('log').scrollTop=$('log').scrollHeight
  $('detail').scrollTop=0
  const summary=files.find(x=>x==='summary.csv')||files.find(x=>x.endsWith('summary_all.csv')||x.endsWith('summary.csv'))||files.find(x=>x.endsWith('.csv'))
  const first=r.key==='persistence'&&files.includes('persistence.png')?'persistence.png':summary||files.find(x=>x.endsWith('.png'))
  if(first&&!comparison)await preview(id,first)
}
function library(){
  if(selected||runs.length)details(selected||runs[0].id)
  else $('detail').textContent='Run an experiment to save its history.'
}
document.addEventListener('click',e=>{
  const button=e.target.closest('[data-id]')
  if(button){selected=button.dataset.id;tab('archive')}
})
$('inspect').onclick=()=>{if(shown){selected=shown;tab('archive')}}
$('refresh').onclick=async()=>{refresh(await api('api/runs'));library()}
async function loadRun(id){
  pause()
  const data=await api('files/'+id+'/result.json')
  run=data;shown=id;$('empty').hidden=true
  water.refresh(runs)
  if(run.rsb_error)notice('RSB unavailable. '+run.rsb_error)
  else if(run.rsb?.j_samples!=null&&run.rsb.j_samples<run.series.t.length)notice('RSB uses the first '+run.rsb.j_samples+' finite J samples. The alignment trace retains '+run.series.t.length+'.')
  controls(run.params)
  const preset=presets.findIndex(([g,l])=>Object.entries({...tools.live.defaults,g,lambda_phase:l}).every(([k,v])=>run.params[k]===v))
  $('presets').value=preset<0?'custom':String(preset)
  $('dirty').textContent='One shared TORMENT state'
  $('time').max=run.series.t.length-1
  index=Math.min(Math.max(1,Math.round(2/run.params.dt)),+$('time').max)
  if(!run.rsb&&state.view==='spec')view('shell')
  render()
  if(!$('returnLab').hidden)showReturn()
  if(!$('focus').hidden)showFocus()
  if(!$('observations').hidden)obs.open(shown,run)
  if(scan==='persistence'&&!$('scanFields').elements.source?.value)selectScan(scan)
}
function busy(on){
  srg.busy(on)
  water.busy(on)
  sims.busy(on)
  $('activity').hidden=!on;$('start').disabled=$('submitScan').disabled=on
  $('stop').disabled=false;$('start').textContent=on?'Run in progress':'▶  Run model'
  $('liveFields').inert=$('presets').disabled=$('reset').disabled=on&&job==='live'
}
async function follow(id,key){
  job=key;busy(true)
  $('activityText').textContent=tools[key].title+' ↗'
  $('activityText').onclick=()=>{selected=id;tab('archive')}
  $('activityDetail').textContent='Preparing…'
  $('stop').onclick=async()=>{$('stop').disabled=true;await api('api/stop',{id})}
  try{
    let r
    do{
      r=await api('job/'+id)
      if(!['running','stopping'].includes(r.status))break
      $('activityDetail').textContent=r.log?.trim().split('\n').at(-1)||'Running…'
      if(selected===id&&$('log')){$('log').textContent=r.log||'Running…';$('log').scrollTop=$('log').scrollHeight}
      await new Promise(res=>setTimeout(res,750))
    }while(true)
    refresh(await api('api/runs'))
    if(r.status==='complete'&&key==='sims_ensemble'&&selected===id&&!$('archive').hidden){
      sims.select(id);tab('sims')
    }else if(r.status==='complete'&&key==='water'&&selected===id&&!$('archive').hidden){
      water.select(id);tab('water')
    }else if(r.status==='complete'&&r.key==='live'){
      await loadRun(id)
      if(!$('archive').hidden&&selected===id)library()
    }else{
      if(!run)$('empty').textContent='Choose a preset and run the model.'
      if(!$('archive').hidden&&selected===id)library()
      else if(!$('scan').hidden||r.status==='failed'){selected=id;tab('archive')}
      notice(r.title+' · '+r.status)
    }
  }finally{job='';busy(false)}
}
async function start(key,params){
  if(job)return
  const p=params??read(key)
  if(!p)return
  if(key==='live')pause()
  job=key;busy(true)
  try{
    const {id}=await api('api/run',{key,params:p})
    refresh(await api('api/runs'))
    if(key!=='live'){selected=id;tab('archive')}
    await follow(id,key)
  }catch(e){job='';busy(false);notice(e.message)}
}
$('start').onclick=()=>start('live')
$('submitScan').onclick=()=>start(scan)
$('about').onclick=()=>$('guide').showModal()
$('close').onclick=()=>$('guide').close()
$('exit').onclick=async()=>{
  $('exit').disabled=true
  try{
    await api('api/exit',{})
  }catch(error){
    $('exit').disabled=false
    notice(error.message)
    return
  }
  // Pause every workspace before hiding it. Queued callbacks still own their elements.
  spaceObserver.disconnect()
  tab('labClosed')
  clearTimeout(toastTimer)
  $('notice').hidden=$('activity').hidden=document.querySelector('header').hidden=true
}
async function main(){
  init=await api('api/init');tools=init.catalog
  configure();refresh(init.runs)
  if(location.hash==='#solids'||!$('solids').hidden)tab('solids')
  const live=runs.find(r=>r.key==='live'&&r.status==='complete')
  if(live)await loadRun(live.id)
  if(location.hash==='#return'||location.hash==='#stack')tab('returnLab')
  if(location.hash==='#focus')tab('focus')
  if(location.hash==='#water')tab('water')
  if(location.hash==='#sims'&&tools.sims_ensemble)tab('sims')
  if(location.hash==='#flow')tab('flow')
  if(location.hash==='#locks')tab('flow','locks')
  if(location.hash==='#time')tab('timeLab')
  if(location.hash==='#ordering')tab('observations','order')
  if(['#probe','#retention'].includes(location.hash))tab('observations','probe')
  const instruments=['fingerprint','memory','grid','axis','tower','harmonics','attractors','averaging','planes','growth','matching','saturation','portal','stability','phase-probe','after-link','clock-test','reset-test','carrier-study','channel-swap']
  instruments.push('cube','cube-arcs','cube-symmetry','cube-network','cube-spin')
  instruments.push('cube-gate','cube-modes','rings','ring-sampling','corridors','gate-trial')
  instruments.push('portal-gate','gate-carriers','gate-recovery','gate-orientation','gate-mirrors','gate-return','gate-panels')
  const instrument=instruments.includes(location.hash.slice(1))
  const isAtlas=()=>/^#atlas(?:-|$)/.test(location.hash)
  window.addEventListener('hashchange',()=>{
    const view=location.hash.slice(1)
    if(view==='solids')tab('solids')
    if(view==='return'||view==='stack')tab('returnLab')
    if(view==='focus')tab('focus')
    if(isAtlas())tab('atlas',view.slice(6))
    if(instruments.includes(view))tab('observations',view)
  })
  if(instrument)tab('observations',location.hash.slice(1))
  if(isAtlas())tab('atlas',location.hash.slice(7))
  const current=runs.find(r=>['running','stopping'].includes(r.status))
  if(current)await follow(current.id,current.key)
  else if(!live&&!instrument&&!isAtlas()&&$('solids').hidden&&!['#ordering','#probe','#retention','#focus','#return','#stack'].includes(location.hash))await start('live')
}
main().catch(e=>{notice(e.message);$('empty').textContent=e.message})
