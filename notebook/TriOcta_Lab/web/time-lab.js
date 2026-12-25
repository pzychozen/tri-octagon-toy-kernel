import {ref,cases,names,grid,smooth,pair,bands,trajectory,geometry,clamp} from './time-math.js'
import {dials,trace,burst,heat,portrait,colors,fmt,times} from './time-plots.js'
import {palette} from './scene.js'
const [mint,gold,blue,pink,ice,lilac]=palette
const $=key=>document.getElementById('rt'+key)
const txt=(k,v)=>$(k).textContent=v
const radio=(el,on)=>{el.classList.toggle('on',on);el.setAttribute('aria-pressed',String(on))}
const opts=items=>Object.entries(items).map(([v,s])=>'<option value="'+v+'">'+s+'</option>').join('')
const row=(label,v)=>'<div class="row">'+label+'<b>'+(v??'—')+'</b></div>'
const group=(label,v)=>'<section><h3>'+label+'</h3>'+v+'</section>'
const big=v=>'<div class="reading">'+v+'</div>'
const key=(label,col)=>'<span><i style="background:'+col+'"></i>'+label+'</span>'
const hint=v=>'<small>'+v+'</small>'
const short=n=>fmt(n,6)
const headers={pair:'Clock pair',burst:'Burst events',atlas:'Selected cell',smooth:'Interior flow'}
const events={peak:'Peak gain',phase:'Largest |Δφ|',reverse:'First reversal',clip:'First clip',recover:'Back to ≤ 1×',equal:'First ρ equality'}
const common=[['k','Warp κ',0,10],['w','Frequency ω',.00001,1],['nu','Coupling ν',.0001,.5],['A','Drive A',.01,2],['E','E₀ (rad)',-.9,.9],['R','Center ρ*',.01,.99],['d','Split δ',1e-9,.005]]
const discrete=[...common,['T','Updates',2,50000,1]]
const interior=[...common,['alpha','Sharpness α',.1,6],['h','Interval h',.001,10]]
const initial=[['r','Initial ρ',.000001,.999999],['f','Initial φ',-20,20]]
const bounds=[['lo','κ min',0,10],['hi','κ max',0,10],['left','ω min',.00001,1],['right','ω max',.00001,1]]
function fields(id,spec,update){
  $(id).innerHTML=spec.map(([k,label,min,max,step='any'])=>'<label>'+label+'<input required id="rt'+id+k+'" type="number" step="'+step+'" min="'+min+'" max="'+max+'"></label>').join('')
  $(id).onchange=ev=>{
    const el=ev.target
    if(!el.checkValidity()){
      el.reportValidity();el.value=el.defaultValue
      return
    }
    el.defaultValue=el.value;update(el.id.slice(id.length+2),el.valueAsNumber)
  }
}
function fill(id,spec,p){
  for(const [k] of spec){
    const el=$(id+k)
    el.value=el.defaultValue=String(p[k]);el.title=el.value
  }
}
function csv(name,headers,rows){
  const file=new Blob([[headers,...rows].map(r=>r.map(v=>typeof v==='number'&&!Number.isFinite(v)?'':v).join(',')).join('\r\n')],{type:'text/csv;charset=utf-8'})
  const link=document.createElement('a')
  link.href=URL.createObjectURL(file);link.download='recursive-'+name+'.csv';link.click()
  setTimeout(()=>URL.revokeObjectURL(link.href),3000)
}
export function timeLab({notice,openLocks}){
  const root=document.getElementById('timeLab')
  let page='pair',rule='offset',p={...ref},all,t=0,full=false,timer=0
  let s={...smooth},a,ts=0,ic={},orbit='center'
  let gridInput={...grid},map,index=0,worker,scanParams,threshold=100
  let topPick,lowerPick
  const isPair=()=>page==='pair'||page==='burst'
  const flow=()=>page==='smooth'
  const atlas=()=>page==='atlas'
  const fixed=()=>Object.fromEntries(['nu','E','R','A','d','T'].map(k=>[k,p[k]]))
  const active=()=>all[rule]
  const cursor=()=>atlas()?Math.floor(index/(map?.g.cols||1)):flow()?ts:t
  const end=()=>atlas()?(map?.g.rows||1)-1:flow()?a.last:p.T
  const column=()=>index%map.g.cols
  function pause(){
    if(timer)cancelAnimationFrame(timer)
    timer=0;txt('Play','▶')
  }
  function calc(reset=true){
    pause()
    if(worker&&JSON.stringify(scanParams)!==JSON.stringify(fixed()))stopScan('Pair settings changed.')
    all=Object.fromEntries(Object.keys(names).map(r=>[r,pair(p,r)]))
    if(reset)t=active().ev.peak
    else t=Math.min(t,p.T)
    fill('Params',discrete,p);$('Align').checked=p.aligned
    for(const [r,v] of Object.entries(all)){
      const b=$('Rules').querySelector('[data-clock="'+r+'"]')
      b.querySelector('b').textContent=times(v.gain[v.ev.peak])
      b.title='Peak gain at step '+v.ev.peak
    }
  }
  function computeFlow(){
    pause()
    const g=geometry(s)
    if(orbit==='running')ic={r:s.R,f:0}
    if(orbit==='center'||orbit==='saddle'){
      if(!g.center){orbit='custom'}
      else ic={r:clamp(g.rc+(orbit==='center'?.04:.001),s.d+.000001,1-s.d-.000001),f:g[orbit].phi}
    }
    ic.r=clamp(ic.r,s.d+.000001,1-s.d-.000001)
    $('Orbit').value=orbit
    fill('IC',initial,ic);fill('FlowParams',interior,s)
    a=trajectory(s,ic.r,ic.f)
    ts=Math.min(120,a.last)
    $('Center').disabled=!g.center?.valid;$('Saddle').disabled=!g.saddle?.valid
    txt('LockHelp',!g.center?'No distinct interior center and saddle.':!g.center.valid||!g.saddle.valid?'Transfer requires |B| ≤ 11 and distinct lock multipliers.':'')
  }
  function show(next){
    pause();page=next;root.dataset.page=page
    for(const b of $('Tabs').children)radio(b,b.dataset.rt===page)
    $('Discrete').hidden=$('Events').hidden=!isPair()
    $('Grid').hidden=$('ToBurst').hidden=!atlas()
    $('Smooth').hidden=$('Links').hidden=!flow()
    $('Top').tabIndex=atlas()?0:-1
    $('Slider').disabled=false
    $('Window').hidden=!isPair()
    $('Start').hidden=$('Play').hidden=$('Speed').hidden=atlas()
    $('Setup').scrollTop=$('Results').scrollTop=0
    txt('StatsTitle',headers[page])
    $('Top').setAttribute('aria-label',headers[page]+' chart')
    $('Slider').setAttribute('aria-label',atlas()?'Kappa row':flow()?'Flow sample':'Update step')
    $('Measure').innerHTML=opts(atlas()?{slice:'Gain by κ'}:flow()?{rho:'State ρ',speed:'Phase rate',error:'H − H₀',gain:'Pair gain'}:
      {...(page==='pair'?{compare:'Four gains'}:{gain:'Gain'}),rho:'States ρ',gap:'Phase gap',tick:'Signed tick',delta:'State gap'})
    $('Measure').disabled=atlas()
    if(!all)calc()
    if(flow()&&!a)computeFlow()
    if(atlas()){
      txt('Fixed','ν '+p.nu+'   A '+p.A+'   E₀ '+p.E+'\nρ* '+p.R+'   δ '+p.d+'\n'+p.T+' updates · edit in Paired clocks')
      if(!worker&&(!map||JSON.stringify(map.p)!==JSON.stringify(fixed()))){
        map=null;scan()
      }
    }
    draw()
  }
  function changeRule(r){
    pause();rule=r
    if(!$('Keep').checked)t=active().ev.peak
    draw()
  }
  function setGrid(g){
    gridInput={...g};$('Rows').value=g.rows;fill('Bounds',bounds,g)
  }
  function stopScan(msg='Scan cancelled'){
    worker?.terminate();worker=null
    txt('Run','Scan grid');txt('Progress',msg)
    for(const el of $('Grid').querySelectorAll('#rtRows,input[id^=rtBounds],#rtOriginal'))el.disabled=false
  }
  function scan(){
    if(worker){stopScan();draw();return}
    const g={...gridInput},params=fixed()
    if(!(g.hi-g.lo>=1e-10&&g.right-g.left>=1e-10)){
      notice('Choose increasing bounds at least 10⁻¹⁰ apart.');return
    }
    const job=new Worker(new URL('./time-worker.js',import.meta.url),{type:'module'})
    worker=job;scanParams=params;txt('Run','Cancel scan');txt('Progress','Computing '+g.rows*g.cols+' cells…')
    for(const el of $('Grid').querySelectorAll('#rtRows,input[id^=rtBounds],#rtOriginal'))el.disabled=true
    job.onerror=()=>{stopScan('Scan failed. Try a smaller grid.');draw()}
    job.onmessage=({data})=>{
      if(job!==worker)return
      if(data.done){txt('Progress','Scanning row '+data.done+' / '+g.rows);return}
      stopScan('Completed '+data.cells.length.toLocaleString('en-US')+' sampled cells.')
      map={...data,p:params,g,ranges:bands(data.cells,g,threshold)}
      index=data.best;draw()
    }
    job.postMessage({g,p:params});draw()
  }
  function adjustThreshold(v){
    threshold=v;$('Threshold').value=v;$('Levels').value=[10,30,100].includes(v)?String(v):''
    if(map)map.ranges=bands(map.cells,map.g,v)
    draw()
  }
  function focus(){
    if(full)return {lo:0,hi:p.T,t}
    const width=Math.min(120,p.T)
    const start=active().ev.peak-72
    const lo=clamp(start,Math.max(0,t-width),Math.min(t,p.T-width))
    return {lo,hi:lo+width,t}
  }
  function plot(opt,lines,log=false,threshold=null){
    $('Keys').innerHTML=lines.map(([k,col])=>key(k,col)).join('')
    lowerPick=trace($('Bottom'),{...opt,log,threshold,series:lines.map(([,col,data])=>[data,col])})
  }
  function renderPair(){
    const z=active(),ev=z.ev,peak=z.gain[ev.peak],opt=focus(),tick=z.tick[t]
    const g=names[rule]
    txt('Title',g+'  ·  step '+t)
    txt('Head','κ '+short(p.k)+'   ω '+short(p.w))
    txt('Tag','#'+t)
    txt('Window',full?'Peak window':'Full run')
    $('AlignLabel').hidden=rule!=='accum'
    for(const b of $('Rules').children)radio(b,b.dataset.clock===rule)
    if(page==='pair'){
      dials($('Top'),z,t)
      txt('Caption','Hand · phase     /     Outer arc · ρ     /     Dashed · reference     /     Trail · 22 updates')
    }else{
      topPick=burst($('Top'),z,opt)
      txt('Caption','Top · signed Δφ     /     Bottom · reference tick     /     Violet · reversal     /     Amber · clip')
    }
    const lines={compare:['external','accum','shared','offset'].map(r=>[names[r],colors[r],all[r].gain]),
      rho:[['ρ−',mint,z.minus],['ρ+',gold,z.plus]],gain:[['|Δρ| / 2δ',mint,z.gain]],
      gap:[['Δφ (rad)',pink,z.gap]],tick:[['φ₀(t + 1) − φ₀(t)',mint,z.tick]]}
    const m=$('Measure').value
    if(m==='delta')lines.delta=[['ρ+ − ρ−',blue,z.plus.map((v,i)=>v-z.minus[i])]]
    plot(opt,lines[m],m==='gain'||m==='compare')
    $('Stats').innerHTML=group('Instantaneous gain',big(times(z.gain[t]))+row('Peak',times(peak))+row('ρ−',fmt(z.minus[t],8))+row('ρ+',fmt(z.plus[t],8))+row('Δρ',fmt(z.plus[t]-z.minus[t],8)))+
      group('Phase · radians',row('φ−',short(z.fm[t]))+row('φ+',short(z.fp[t]))+row('Δφ',fmt(z.gap[t],8))+row('Reference tick',short(tick))+row('|tick|',short(Math.abs(tick))))
    for(const b of $('Jumps').children){
      const i=ev[b.dataset.event]
      b.disabled=i==null;b.querySelector('b').textContent=i??'—';b.classList.toggle('on',t===i)
    }
    $('Extra').innerHTML='<h3>At the peak</h3>'+hint((ev.clip==null?'No lower clip in this run.':ev.peak<ev.clip?'Peak precedes the first clip by '+(ev.clip-ev.peak)+' updates.':ev.peak===ev.clip?'Peak and first clip coincide.':'Peak follows the first clip by '+(ev.peak-ev.clip)+' updates.')+(z.clip[t]?' Lower clip at this step.':''))
  }
  function renderAtlas(){
    for(const k of ['Best','ToBurst','Refine','Export','Prev','Next','Slider'])$(k).disabled=!map||!!worker
    if(!map){
      for(const el of [$('Top'),$('Bottom')])el.width=el.width
      for(const k of ['Stats','Extra','Head','Caption','Tag','Keys'])txt(k,'')
      txt('Title',worker?'Sampling the gain grid…':'Choose bounds and scan the grid.')
      return
    }
    const {g,cells,best,ranges}=map,j=column(),i=cursor(),v=cells[index]
    const hits=ranges.reduce((sum,r)=>sum+(r.length?1:0),0)
    const intervals=ranges[j],get=k=>cells[k*g.cols+j]
    txt('Title','Own offset · '+g.rows+' × '+g.cols+(worker?'  ·  previous scan':''))
    txt('Head',hits+' / '+g.cols+' frequencies ≥ '+threshold+'×')
    txt('Tag',i+' · '+j)
    topPick=heat($('Top'),map,index,threshold)
    txt('Caption','Select a cell or use arrow keys  ·  White line shows the first crossing'+(g.rows>300?'  ·  Peak per pixel row':''))
    const data=Array.from({length:g.rows},(_,k)=>get(k).gain)
    plot({lo:0,hi:g.rows-1,t:i,axis:n=>fmt(get(n).k,6)},[['ω '+fmt(v.w,6),mint,data]],true,threshold)
    $('Keys').innerHTML+=key(threshold+'×',gold)
    $('Stats').innerHTML=group('Peak gain',big(times(v.gain))+row('Peak step',v.peak)+row('First clip',v.clip)+row('First ρ equality',v.equal)+
      hint(v.clip==null?(v.equal==null?'No clip through the horizon.':'No clip through equality. Replay continues past this step.'):v.peak<v.clip?'Peak before clip':v.peak===v.clip?'Peak at clip':'Peak after clip'))+
      group('Grid coordinates','<div class="rtValue">κ '+v.k+'<br>ω '+v.w+'</div>'+row('Row · column',i+' · '+j)+row('Grid max',times(cells[best].gain)))
    $('Extra').innerHTML='<h3>κ at gain ≥ '+threshold+'×</h3>'+hint(intervals.length?'Sampled intervals at this ω. Select a range to visit its first row.':'No crossing at this frequency.')+
      intervals.map(([l,h])=>'<button data-interval="'+l+'">'+fmt(get(l).k,7)+(h===l?'':' – '+fmt(get(h).k,7))+'</button>').join('')
  }
  function renderFlow(){
    const {geo,last,peak,valid}=a,m=$('Measure').value
    txt('Title','Smooth flow  ·  t '+(ts/10).toFixed(1));txt('Tag','t '+(ts/10).toFixed(1))
    txt('Head','max |ΔH|  '+a.maxError.toExponential(2))
    portrait($('Top'),a,ts)
    txt('Caption',last<1200?'Interior path stopped at t = '+last/10+' before boundary exit.':!valid?'Perturbed path left the interior. Later gain is unavailable.':
      'Teal · level through start    /    Violet · clock stall    /    Amber · saddle level')
    plot({lo:0,hi:last,t:ts,axis:i=>fmt(i/10,1)},[[{rho:'ρ(t)',speed:'dφ/dt',error:'ΔH',gain:'|Δρ| / 2δ'}[m],{rho:mint,speed:lilac,error:gold,gain:mint}[m],a[m]]],m==='gain')
    $('Stats').innerHTML=group('Clock speed',big(short(a.speed[ts]))+row('ρ',fmt(a.rho[ts],8))+row('φ (rad)',short(a.phi[ts]))+row('Pair gain',times(a.gain[ts]))+row('Peak gain',times(a.gain[peak])))+
      group('Conserved quantity',row('H',fmt(a.value[ts],9))+row('H − H₀',a.error[ts].toExponential(3))+row('Max |ΔH|',a.maxError.toExponential(3)))+
      group('Clock stall',row('κ onset',short(geo.stall))+row('Interior ρ',geo.rc>0?fmt(geo.rc,8):'—')+row('Local σ',short(geo.sigma)))
    $('Extra').innerHTML=geo.center?'<h3>Local spectra · h '+s.h+'</h3>'+['center','saddle'].map(k=>{
      const g=geo[k]
      return row(k==='center'?'Center φ':'Saddle φ',short(g.phi))+row('q',short(g.q))+row('Lock B',fmt(g.B,8))
    }).join('')+hint('Only the two sampled multipliers transfer.'):hint(geo.rc>0?'No distinct equilibria for |E₀| ≥ A.':'No interior clock stall at these settings.')
  }
  function draw(){
    if(root.hidden||!all)return
    topPick=lowerPick=null
    $('Export').disabled=false
    if(atlas())renderAtlas()
    else if(flow())renderFlow()
    else renderPair()
    const i=cursor(),max=end()
    $('Slider').max=max;$('Slider').value=i
    $('Prev').disabled=i===0||atlas()&&!!worker
    $('Next').disabled=i===max||atlas()&&!!worker
    txt('Index',atlas()?'κ row '+i:flow()?'t '+(i/10).toFixed(1):'n '+i)
  }
  function seek(n,stop=true){
    if(stop)pause()
    n=clamp(n,0,end())
    if(atlas()){if(!map||worker)return;index=n*map.g.cols+column()}
    else if(flow())ts=n
    else t=n
    draw()
  }
  function play(){
    if(timer){pause();return}
    if(cursor()===end())seek(0)
    txt('Play','Ⅱ')
    let last=performance.now()
    const frame=now=>{
      const rate=+$('Speed').value,steps=Math.floor((now-last)*rate/1000)
      if(steps>0){seek(cursor()+steps,false);last+=steps*1000/rate}
      if(cursor()===end()){pause();return}
      timer=requestAnimationFrame(frame)
    }
    timer=requestAnimationFrame(frame)
  }
  function exportData(){
    if(atlas()){
      const {cells,g,p:params,ranges}=map
      const meta={...params,...g,threshold}
      csv('atlas',['row','column','kappa','omega','gain','peak_step','first_clip','first_equal','observed_through','stop_reason','above_threshold','interval_start','first_crossing',...Object.keys(meta)],
        cells.map(({k,w,gain,peak,clip,equal},n)=>{
          const j=n%g.cols,i=Math.floor(n/g.cols)
          return [i,j,k,w,gain,peak,clip,equal,equal??params.T,equal==null?'horizon':'equal',+(gain>=threshold),+ranges[j].some(([l])=>l===i),+(ranges[j][0]?.[0]===i),...Object.values(meta)]
        }))
    }else if(flow()){
      const {k,w,R,d,E,A,nu,h,alpha}=s,meta={k,w,R,d,E,A,nu,h,alpha,...ic}
      csv('interior',['time','rho','phi','phase_speed','H','H_minus_H0','pair_gain','center_B','saddle_B',...Object.keys(meta)],
        Array.from({length:a.last+1},(_,i)=>[i/10,a.rho[i],a.phi[i],a.speed[i],a.value[i],a.error[i],a.gain[i],a.geo.center?.B,a.geo.saddle?.B,...Object.values(meta)]))
    }else{
      const arrays=['minus','plus','center','fm','fp','fc','gap','gain','tick','clip']
      csv('clocks',['step','selected_rule','rho_minus','rho_plus','rho_reference','phi_minus','phi_plus','phi_reference','phase_gap','gain','reference_tick','clip_mask',...Object.keys(names).map(k=>'gain_'+k),...Object.keys(p)],
        Array.from({length:p.T+1},(_,i)=>[i,rule,...arrays.map(k=>active()[k][i]),...Object.values(all).map(z=>z.gain[i]),...Object.values(p)]))
    }
  }
  $('Case').innerHTML=opts({...cases.map(c=>c[0]),custom:'Custom / atlas cell'})
  $('Case').onchange=()=>{
    const v=$('Case').value
    if(v==='custom')return
    p={...cases[+v][1]};rule='offset';full=false;calc();draw()
  }
  for(const [r,name] of Object.entries(names)){
    const b=document.createElement('button')
    b.dataset.clock=r;b.innerHTML=key(name,colors[r])+'<b></b>';b.onclick=()=>changeRule(r)
    $('Rules').append(b)
  }
  for(const [k,label] of Object.entries(events)){
    const b=document.createElement('button')
    b.dataset.event=k;b.innerHTML=label+'<b></b>';b.onclick=()=>seek(active().ev[k])
    $('Jumps').append(b)
  }
  $('Align').onchange=()=>{p.aligned=$('Align').checked;calc();draw()}
  fields('Params',discrete,(k,v)=>{p[k]=v;$('Case').value='custom';calc();draw()})
  fields('Bounds',bounds,(k,v)=>{gridInput[k]=v;txt('Progress','Press Scan grid to apply new bounds.')})
  fields('FlowParams',interior,(k,v)=>{
    s[k]=v;const keep=ts
    computeFlow();if(k==='h')ts=keep
    draw()
  })
  fields('IC',initial,(k,v)=>{
    if(k==='r'&&(v<=s.d||v>=1-s.d)){
      notice('Both initial states must lie inside (0, 1).');fill('IC',initial,ic);return
    }
    orbit='custom';ic[k]=v;computeFlow();draw()
  })
  setGrid(grid)
  $('Rows').onchange=()=>{gridInput.rows=+$('Rows').value;txt('Progress','Press Scan grid to apply the resolution.')}
  $('Run').onclick=scan
  $('Original').onclick=()=>{setGrid(grid);scan()}
  $('Best').onclick=()=>{index=map.best;draw()}
  $('Refine').onclick=()=>{
    const {g,cells}=map,{k,w}=cells[index],dk=(g.hi-g.lo)/(g.rows-1)*2,ratio=(g.right/g.left)**(2/(g.cols-1))
    setGrid({...g,rows:gridInput.rows,lo:Math.max(g.lo,k-dk),hi:Math.min(g.hi,k+dk),left:Math.max(g.left,w/ratio),right:Math.min(g.right,w*ratio)})
    scan()
  }
  $('Levels').onchange=()=>{if($('Levels').value)adjustThreshold(+$('Levels').value)}
  $('Threshold').onchange=()=>{
    if(!$('Threshold').checkValidity()||!$('Threshold').value){$('Threshold').value=threshold;notice('Choose a threshold from 1 to 10⁸.');return}
    adjustThreshold(+$('Threshold').value)
  }
  $('ToBurst').onclick=()=>{
    const {k,w}=map.cells[index]
    p={...p,...map.p,k,w};rule='offset';$('Case').value='custom';full=false;calc();show('burst')
  }
  $('Extra').onclick=ev=>{if(ev.target.dataset.interval!=null)seek(+ev.target.dataset.interval)}
  $('Orbit').onchange=()=>{
    orbit=$('Orbit').value
    if(['center','saddle'].includes(orbit)&&!geometry(s).center){
      notice('These parameters have no distinct interior center and saddle.')
    }
    computeFlow();draw()
  }
  $('Copy').onclick=()=>{s={...s,...p};computeFlow();draw()}
  for(const which of ['Center','Saddle'])$(which).onclick=()=>{
    const g=a.geo[which.toLowerCase()]
    if(g?.valid)openLocks(g.B)
  }
  $('Play').onclick=play
  $('Start').onclick=()=>seek(0)
  $('Slider').oninput=()=>seek(+$('Slider').value)
  $('Next').onclick=()=>seek(cursor()+1)
  $('Prev').onclick=()=>seek(cursor()-1)
  $('Window').onclick=()=>{full=!full;if(!full)seek(active().ev.peak);else draw()}
  $('Measure').onchange=draw
  $('Reset').onclick=()=>{
    if(atlas()){stopScan();adjustThreshold(100);setGrid(grid);scan();return}
    if(flow()){orbit='center';s={...smooth};computeFlow()}
    else{$('Keep').checked=false;$('Case').value='0';$('Case').onchange()}
    show(page)
  }
  for(const el of $('Tabs').children)el.onclick=()=>show(el.dataset.rt)
  $('Info').onclick=()=>{pause();$('Methods').showModal()}
  $('Close').onclick=()=>$('Methods').close()
  $('Export').onclick=exportData
  function pick(e){
    const upper=e.target===$('Top'),fn=upper?topPick:lowerPick
    if(!fn||atlas()&&worker)return
    const n=fn(e.offsetX,e.offsetY)
    if(atlas()&&upper){index=n;draw()}
    else seek(n)
  }
  for(const el of [$('Top'),$('Bottom')]){
    el.onpointerdown=e=>{el.setPointerCapture(e.pointerId);pick(e)}
    el.onpointermove=e=>{if(el.hasPointerCapture(e.pointerId))pick(e)}
  }
  root.addEventListener('keydown',e=>{
    if(!atlas()||!map||worker||e.target.matches('input,select'))return
    const {cols}=map.g
    if(!['ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].includes(e.key))return
    e.preventDefault()
    if(e.key==='ArrowUp'||e.key==='ArrowDown')seek(cursor()+(e.key==='ArrowUp'?1:-1))
    else{index=cursor()*cols+clamp(column()+(e.key==='ArrowLeft'?-1:1),0,cols-1);draw()}
  })
  new ResizeObserver(draw).observe($('Top'))
  new ResizeObserver(draw).observe($('Bottom'))
  return {pause,open(){show(page)}}
}
