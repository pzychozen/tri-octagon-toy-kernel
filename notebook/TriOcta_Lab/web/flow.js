import {phi,turn,observe,filterPowers,matrices,modeSeries,spectrum,closures,dualSeries,lockSweep} from './flow-math.js'
import {portrait,matrixHtml,lockPortrait} from './flow-plots.js'
import {lines} from './sims-plots.js'
import {palette} from './scene.js'
const [teal,warm,blue,pink,ice,violet]=palette
const $=id=>document.getElementById('fl'+id)
const txt=(id,s)=>$(id).textContent=s
const fmt=(x,n=4)=>!Number.isFinite(x)?'—':Math.abs(x)>=1e4||Math.abs(x)>0&&Math.abs(x)<10**-n?x.toExponential(2):x.toFixed(n)
const pct=x=>x==null?'—':fmt(x*100,3)+'%'
const sub=t=>'<h3>'+t+'</h3>',note=t=>'<small>'+t+'</small>'
const row=(key,v,color='')=>'<div class="row"><span>'+key+'</span><b style="color:'+color+'">'+v+'</b></div>'
const main=v=>'<div class="reading">'+v+'</div>'
const dot=c=>'<i style="background:'+c+'"></i>'
const rootLabel=([x,y])=>fmt(x,3)+(y?(y<0?' − ':' + ')+fmt(Math.abs(y),3)+'i':'')
const ratio=(x,y)=>y===0?'undefined':fmt(x/y,5)
const presets={pair:[.6,.6,-.925],flip:[-.5,.5,phi/2],grow:[.85,.7,-1.5],repeat:[.75,.75,0],decay:[.65,.3,.08]}
const rays={mix:[-1,1,.16],transport:[-1,1,0],gradient:[-1,0,.35],gold:[-1,1,phi]}
const examples={24:[.0002,.6668],62:[.0002,.6668],308:[.0005,.667]}
const high=(arrays,min=1)=>arrays.reduce((m,a)=>a.reduce((r,x)=>x==null?r:Math.max(r,Math.abs(x)),m),min)
function liveSource({run,index,shown}){
  if(!run)throw Error('Open an Observatory recording first.')
  const {series:a,params}=run
  const omega=a.t.map((_,j)=>[0,1,2].flatMap(i=>{
    const r=a['mag'+i][j],p=a['arg'+i][j]
    return r==null||p==null?[null,null]:[r*Math.cos(p),r*Math.sin(p)]
  }))
  return {trace:{params,omega,series:{v:a.v_rec}},source:shown,index}
}
function fitted(data,j,window){
  const n=data.A.length,m=Math.min(window||n,n),start=Math.max(0,Math.min(n-m,j-Math.floor(m/2)))
  let lo=1,hi=0
  for(const k of ['A','B','faceA','faceB'])for(let i=start;i<start+m;i++){
    const v=data[k][i]
    if(v!=null){lo=Math.min(lo,v);hi=Math.max(hi,v)}
  }
  const pad=Math.max(.002,(hi-lo)*.16)
  return hi<lo?[0,1]:[Math.max(0,lo-pad),Math.min(1,hi+pad)]
}
function table(headers,rows){
  return '<table class="flTable"><thead><tr>'+headers.map(t=>'<th>'+t+'</th>').join('')+
    '</tr></thead><tbody>'+rows.map(cells=>'<tr>'+cells.map(v=>'<td>'+v+'</td>').join('')+'</tr>').join('')+'</tbody></table>'
}
export function flowLab({api,notice,current}){
  const root=document.getElementById('flow')
  let page='interference',sourceKey='24',rec,base,powers,attached,loading=false,request=0,timer=0
  let mode={x0:1,m0:0},dual={},idx={obs:0,mode:4,dual:45,locks:100},focus={},dataset,max,meta,events
  const observer=()=>page==='interference'||page==='matrix'
  const family=()=>observer()?'obs':page==='closure'?$('Family').value:page==='locks'||page==='dual'?page:'mode'
  const eta=()=>+$('Eta').value/100
  const channels=()=>$('Filter').value==='channels'
  const isSector=()=>$('Basis').value==='modes'
  const readIndex=()=>idx[family()]
  const inputs=[
    ['a','Mode a',-1.5,1.5],['rho','Memory ρ',0,.95],['gamma','Gain γ',-2,2],
    ['lambda','Curvature λ',-1.5,1.5],['b','Transport b',0,2],['d','Selection d',0,4]]
  function parameter([k,name,min,max]){
    return '<div class="flParam"><div class="row"><span>'+name+'</span><input id="flN'+k+'" type="number" required aria-label="'+name+'" min="'+(k==='gamma'?-32:min)+'" max="'+max+'" step="any"></div>'+
      '<input type="range" id="flR'+k+'" aria-label="'+name+' slider" min="'+min+'" max="'+max+'" step="0.001"></div>'
  }
  $('ModeParams').innerHTML=inputs.slice(0,3).map(parameter).join('')
  $('TimeParams').innerHTML=inputs.slice(3).map(parameter).join('')
  const locks=lockExperiment({parameter,render,notice,pause,
    changeIndex:j=>{idx.locks=j;focus={}},
    current:()=>idx.locks,
    plot:(series,metadata,title,keys,limits,options)=>{
      dataset=series;max=series.delta.length-1;meta=metadata
      txt('Sub',title);chart(false,keys,limits,options)
    }
  })
  function sync(){
    // Allow a transferred reciprocal mode outside the usual slider interval.
    const extent=Math.max(1.5,Math.ceil(Math.abs(mode.a)*1000)/1000)
    $('Na').min=$('Ra').min=-extent;$('Na').max=$('Ra').max=extent
    for(const [k] of inputs){
      const v=mode[k]??dual[k]
      $('N'+k).value=v
      if(k==='gamma')$('Rgamma').min=Math.min(-2,Math.floor(v))
      $('R'+k).value=v
    }
    $('X').value=mode.x0;$('M').value=mode.m0
  }
  function setMode(key){
    const [a,rho,gamma]=presets[key]
    mode={a,rho,gamma,x0:1,m0:0};$('Preset').value=key;sync()
  }
  function setRay(key){
    const [lambda,b,d]=rays[key]
    dual={lambda,b,d};$('Ray').value=key;sync()
  }
  function adjust(k,v){
    if(k in mode){mode[k]=v;$('Preset').value='custom'}
    else {dual[k]=v;$('Ray').value='custom'}
    if(k==='gamma')$('Rgamma').min=Math.min(-2,Math.floor(v))
    if($('R'+k))$('R'+k).value=v
    focus={};render()
  }
  setMode('pair');setRay('mix')
  for(const [k] of [...inputs,['x0'],['m0']]){
    const el=$(k==='x0'?'X':k==='m0'?'M':'N'+k),slide=$('R'+k)
    if(slide)slide.oninput=()=>{el.value=slide.value;adjust(k,+el.value)}
    el.onchange=()=>{
      if(!el.checkValidity()){notice(el.validationMessage);sync();return}
      adjust(k,el.valueAsNumber)
    }
  }
  function pause(){clearInterval(timer);timer=0;txt('Play','▶');locks.stopTurn()}
  function seek(j){if(loading||!dataset)return;idx[family()]=Math.max(0,Math.min(j,max));render()}
  function busy(flag){
    loading=flag;root.setAttribute('aria-busy',String(flag))
    if(flag)txt('Status','Reading Ω…')
    for(const id of ['CSV','Go','Hit','PairEnd','Time','Play','Prev','Next','Start','End'])$(id).disabled=flag
  }
  function apply(){
    txt('Amount',Math.round(eta()*100)+'%')
    txt('Meaning',channels()?'η = 0 removes all cross terms in the three original channels.':'η = 0 removes only interference between the common and transverse parts.')
    if(base)powers=filterPowers(base,eta(),channels())
  }
  async function recording(key){
    pause()
    const id=++request
    busy(true)
    try{
      let next
      if(key==='sims')next=attached
      else if(key==='live')next=liveSource(current())
      else{
        const [eps,g]=examples[key]
        const trace=await api('api/sims',{source:'archive',trace:true,seed:+key,eps,g})
        next={trace,source:'archive',index:trace.omega.length-2}
      }
      if(id!==request)return
      if(!next?.trace?.omega?.length)throw Error('Choose a recorded seed first.')
      const {omega,series}=next.trace
      base=observe(omega)
      rec=next;sourceKey=key;$('Source').value=key
      idx.obs=next.index
      events={hit:series.v.findLastIndex(v=>v!=null&&v>=.8),end:base.pair.findLastIndex(v=>v!=null)}
      apply()
    }catch(e){
      if(id!==request)return
      notice(e.message);$('Source').value=sourceKey
    }finally{
      if(id===request){busy(false);render()}
    }
  }
  function show(name){
    pause()
    if(name==='closure'&&['modes','dual'].includes(page))$('Family').value=family()
    focus={};page=name;root.dataset.page=name
    const obs=observer(),memory=family()==='mode'
    for(const el of $('Tabs').children){
      el.classList.toggle('on',el.dataset.flow===page)
      el.setAttribute('aria-pressed',String(el.dataset.flow===page))
    }
    const lock=page==='locks'
    $('LockInputs').hidden=$('LockHelp').hidden=!lock
    $('Top').setAttribute('aria-label',lock?'Four reciprocal locks and their two squares':'Optical powers or phase portrait')
    $('Bottom').setAttribute('aria-label',lock?'Control sweep by perturbation δ':'Sample history')
    $('Time').setAttribute('aria-label',lock?'Perturbation δ in thousandths':'Current sample')
    if(!lock)$('Time').removeAttribute('aria-valuetext')
    $('Stats').scrollTop=0
    root.querySelector('.scroller').scrollTop=0
    $('Observation').hidden=!obs
    $('ModalInputs').hidden=!memory
    $('DualInputs').hidden=obs||memory||lock
    $('ClosureInputs').hidden=page!=='closure'
    $('MatrixControls').hidden=name!=='matrix';$('OptControls').hidden=name!=='interference'
    $('Matrices').hidden=name!=='matrix';$('Closures').hidden=name!=='closure'
    $('Top').hidden=name==='matrix'||name==='closure'
    txt('Left',lock?'Lock inputs':obs?'Recording':memory?'Mode inputs':'Flow inputs')
    txt('Scope',lock?'Independent geometry':obs?'Read-only observation':'Independent linear model')
    txt('Go',lock?'Open in Modes ↗':name==='interference'?'Coherence matrix ↗':name==='matrix'?'Interference ↗':name==='closure'?(memory?'Inspect mode ↗':'Inspect ray ↗'):'Compare closures ↗')
    $('Go').disabled=loading
    if(!obs&&loading){request++;busy(false);$('Source').value=sourceKey}
    if(obs&&!loading&&(!rec||sourceKey==='live'&&rec.source!==current().shown))recording(sourceKey)
    else render()
  }
  function chart(top,keys,limits,options={}){
    const name=top?'Top':'Bottom',legend=$(top?'Keys':'Keys2')
    const chosen=keys.find(([k])=>focus[name]===k)
    legend.innerHTML=keys.map(d=>'<button title="Isolate or restore" class="'+(chosen&&chosen!==d?'off':'')+'">'+dot(d[2])+d[1]+'</button>').join('')
    Array.from(legend.children).forEach((b,i)=>b.onclick=()=>{focus[name]=chosen===keys[i]?null:keys[i][0];render()})
    lines($(name),dataset,chosen?[chosen]:keys,readIndex(),observer()?+$('Window').value:0,limits,seek,options)
  }
  function readings(){
    const {omega,params:p}=rec.trace,j=idx.obs
    dataset=powers;max=omega.length-1
    const at=k=>powers[k][j],pair=at('pair'),v=k=>pct(at(k))
    txt('Status','Seed '+p.seed+' · η '+fmt(eta(),2))
    txt('Heading',page==='matrix'?'Coherence':'Face power')
    txt('Context','g '+p.g+' · ε '+p.eps+'\n'+(max+1).toLocaleString('en-US')+' samples · dt '+p.dt)
    $('Hit').disabled=events.hit<0;$('PairEnd').disabled=events.end<0
    $('Hit').title=events.hit<0?'No hit in this record':'Sample '+events.hit
    meta={source:rec.source,seed:p.seed,g:p.g,eps:p.eps,dt:p.dt,lambda_phase:p.lambda_phase,k3_scale:p.k3_scale,
      eta:eta(),filter:$('Filter').value,basis:$('Basis').value}
    const value=matrices(omega[j],omega[j+1],eta(),channels(),isSector())
    let html=''
    if(page==='matrix'){
      const compare=$('Compare').value
      txt('Title',isSector()?'Sector coordinates':'Channel coordinates')
      $('Keys').innerHTML='<span>'+dot(teal)+'Diagonal</span><span>'+dot(blue)+'Cross terms</span>'
      $('Matrices').innerHTML=matrixHtml(compare==='raw'?'Original D':'Mean of j and j + 1',value?.[compare],isSector())+
        matrixHtml('Filtered D · η '+fmt(eta(),2),value?.filtered,isSector())
      txt('Caption','Real and imaginary parts · brightness tracks magnitude. Changing coordinates preserves purity.')
      txt('Sub','Purity · Tr(D²)')
      chart(false,[['purity','Filtered',teal],['pairPurity','Adjacent mean',warm],['channelPurity','Channel diagonal',blue]],[0,1],{dash:'pairPurity'})
      html=sub('Filtered purity')+main(fmt(at('purity'),6))+row('Original',value?'1.000000':'—')+
        row('Pair mean',fmt(at('pairPurity'),6),warm)+row('Matrix distance',fmt(value?.error,6))+
        note('Frobenius distance from the filtered matrix to the adjacent mean.')+
        sub('Complete separation')+row('Common / transverse',fmt(at('sectorPurity'),5))+row('Three channels',fmt(at('channelPurity'),5))
    }else{
      txt('Title','x = 1.5 · both faces')
      chart(true,[['power','Recorded',blue],['selected','Filtered',teal],['pair','Pair mean',warm]],[0,1],{dash:'pair'})
      txt('Caption','550 nm · y = 0. Each pair covers j and j + 1. Select a line label to separate overlapping traces.')
      const plot=$('Plot').value
      if(plot==='faces'||plot==='zoom'){
        txt('Sub',plot==='zoom'?'x = 1 · fitted scale':'x = 1 · full scale')
        chart(false,[['A','Raw A',blue],['B','Raw B',violet],['faceA','Filtered A',teal],['faceB','Filtered B',warm]],plot==='zoom'?fitted(powers,j,+$('Window').value):[0,1])
      }else if(plot==='error'){
        txt('Sub','Pair mean − filtered')
        const bound=high([powers.error,powers.sectorError],.0001)*1.05
        chart(false,[['error','Selected',teal],['sectorError','Sector η = 0',warm]],[-bound,bound],{level:0,dash:'sectorError'})
      }else{
        txt('Sub','Normalized power')
        chart(false,[['center','Center',warm],['p1','Channel 1',teal]],[0,1],{level:.5})
      }
      html=sub('Filtered · x = 1.5')+main(v('selected'))+row('Recorded',v('power'),blue)+
        row('Pair mean',v('pair'),warm)+row('Mean − filtered',pair==null?'—':fmt(at('error')*100,5)+' pp')+
        note('Difference in percentage points.')+sub('Single-frame controls')+
        row('Sector η = 0',v('sector'))+row('Channels η = 0',value?'33.333%':'—')+
        sub('Filtered · x = 1')+row('Face A',v('faceA'),teal)+row('Face B',v('faceB'),warm)
    }
    if(!value)html=note('No finite nonzero triad at this sample.')+html
    else if(pair==null)html+=note('No valid adjacent pair here.')
    $('Stats').innerHTML=html+sub('Original triad')+row('Center c',v('center'))+row('Channel 1',v('p1'))+
      row('log₁₀ intensity',fmt(at('logK')))+row('Velocity',fmt(rec.trace.series.v[j]))+
      note(rec.source==='archive'?'Reference replay':sourceKey==='live'?'Loaded Observatory trace':'Saved SIMS sweep')
    txt('Index','#'+j+' · t '+fmt(j*p.dt,5))
  }
  function memory(){
    const j=idx.mode,s=spectrum(mode),control=closures(mode),close=page==='closure'
    const {a,rho,gamma}=mode
    dataset=modeSeries(mode);max=60
    meta={...mode,edge_gamma:control.edge,golden_gamma:control.gold,kappa:s.kappa,discriminant:s.D,spectral_radius:s.radius}
    txt('Status',s.stability);txt('Heading','Modal spectrum')
    txt('Index','Step '+j)
    if(close){
      const labels=['Chosen','Edge','Golden']
      const rows=control.rows.map((r,i)=>[dot([teal,blue,warm][i])+labels[i],fmt(r.gamma,4),fmt(r.kappa,4),r.kind,fmt(r.radius,4)])
      txt('Title','Memory gain · same a and ρ')
      $('Keys').textContent='φ = '+fmt(phi,6)
      $('Closures').innerHTML='<div class="flFormula">κ = γ / (1 − ρ)</div>'+table(['Rule','γ','κ','Roots','Radius'],rows)
      txt('Caption','Edge sets the discriminant to zero. Golden imposes κ = φ. A spectral radius below 1 gives linear decay.')
      dataset.edge=modeSeries(mode,control.edge).norm
      dataset.gold=modeSeries(mode,control.gold).norm
      txt('Sub','Amplitude ‖(x, m)‖')
      chart(false,[['norm','Chosen',teal],['edge','Edge',blue],['gold','Golden',warm]],[0,high([dataset.norm,dataset.edge,dataset.gold])*1.04],{dash:'gold'})
    }else{
      txt('Title','State and memory')
      $('Keys').innerHTML='<span>'+dot(blue)+'Start</span><span>'+dot(teal)+'Path</span><span>'+dot(warm)+'Step '+j+'</span>'
      portrait($('Top'),dataset,j,s.roots,seek)
      txt('Caption','x′ = a x + γ m    ·    m′ = (1 − ρ)x + ρm    ·    Both updates read the same previous sample.')
      txt('Sub','Modal history')
      const b=high([dataset.x,dataset.m,dataset.norm])*1.04
      chart(false,[['x','State x',teal],['m','Memory m',warm],['norm','Norm',blue]],[-b,b])
    }
    const stable=control.lo<control.hi
    $('Stats').innerHTML=sub('Spectral radius')+main(fmt(s.radius,6))+note(s.kind+' · '+s.stability)+
      row('λ +',rootLabel(s.roots[0]),teal)+row('λ −',rootLabel(s.roots[1]),pink)+
      row('Discriminant',fmt(s.D))+row('κ',fmt(s.kappa))+
      (s.angle?row('Angle / step',fmt(s.angle)+' rad')+row('Loss / rad',fmt(s.loss)):'')+
      sub('Step '+j)+row('x',fmt(dataset.x[j]),teal)+row('m',fmt(dataset.m[j]),warm)+row('Norm',fmt(dataset.norm[j],6))+
      (close?row('Edge norm',fmt(dataset.edge[j]),blue)+row('Golden norm',fmt(dataset.gold[j]),warm):'')+
      (Math.abs(s.T)<1e-13?row('K² factor',fmt(-s.d,6))+note('Zero trace gives a scalar two-step map.'):'')+
      sub('Golden stability')+(stable?note(fmt(control.lo,5)+' &lt; a &lt; '+fmt(control.hi,5))+
        row('At this a',control.lo<a&&a<control.hi?'Inside':'Outside') : note('No strictly stable interval at this ρ.'))+
      note('For imposed κ = φ only. This describes the linearized mode.')
  }
  function ray(){
    const j=idx.dual,{lambda,b,d}=dual,close=page==='closure'
    dataset=dualSeries(dual);max=180
    const slope=b===0?null:d/b,turnFactor=b===0||lambda===0?null:Math.exp(Math.sign(lambda)*turn*slope)
    meta={...dual,r:slope,phi}
    txt('Index','#'+j+' · h '+fmt(dataset.h[j],2))
    txt('Heading','Mixed flow')
    txt('Status',lambda===0?'Stationary':d===0?'Fixed radius':lambda<0?'Contracting':'Expanding')
    if(close){
      txt('Title','Dual-time balance')
      $('Keys').textContent='φ = '+fmt(phi,6)
      const scale=Math.exp(Math.sign(lambda)*turn*phi)
      const rows=[['Current',ratio(d,b),fmt(d),fmt(turnFactor,6),fmt(dataset.norm[j])],
        ['Golden',b?fmt(phi):'—',b?fmt(phi*b):'—',b&&lambda?fmt(scale,6):'—',fmt(dataset.golden[j])]]
      $('Closures').innerHTML='<div class="flFormula">r = dτ / dt = d / b</div>'+table(['Ray','r','d','Per turn','Radius'],rows)
      txt('Caption',b?'The golden ray keeps b and λ fixed and sets d = φ b. Its amplitude is compared at the same h.':'Pure selection has no defined slope. Set b above zero to compare rays.')
      txt('Sub','Envelope comparison')
      chart(false,[['norm','Chosen',teal],['golden','Golden',warm]],[0,high([dataset.norm,dataset.golden])*1.04],{dash:'golden'})
    }else{
      txt('Title','Transport and selection')
      $('Keys').innerHTML='<span>'+dot(blue)+'Start</span><span>'+dot(teal)+'Path</span><span>'+dot(warm)+'Current</span>'
      portrait($('Top'),dataset,j,null,seek)
      txt('Caption','Radius exp(λτ) · angle λt · each step advances h by π/90 on the chosen ray.')
      txt('Sub','Plane coordinates')
      const bound=high([dataset.norm])*1.04
      chart(false,[['x','x',teal],['m','y',warm],['norm','Envelope',blue]],[-bound,bound])
    }
    $('Stats').innerHTML=sub('Current radius')+main(fmt(dataset.norm[j],6))+
      row('Angle',fmt(dataset.angle[j]/turn*360,2)+'°')+row('x',fmt(dataset.x[j]),teal)+row('y',fmt(dataset.m[j]),warm)+
      row('C = λR²/2',fmt(dataset.score[j],5))+sub('Ray coordinates')+
      row('Transport t',fmt(dataset.t[j]))+row('Selection τ',fmt(dataset.tau[j]))+row('Slope r',ratio(d,b))+
      row('Per turn',turnFactor==null?'—':turnFactor===Infinity?'overflow':fmt(turnFactor,6))+
      note(!b||!lambda?'No angular advance on this ray.':'Amplitude factor for one complete turn.')+
      sub('Golden comparison')+row('φ',fmt(phi,6))+row('Golden radius',fmt(dataset.golden[j],6),warm)+
      note('Same transport time. The golden slope is imposed independently of the memory gain.')
  }
  function render(){
    if(root.hidden||loading)return
    if(observer()){
      if(!rec){txt('Status','Select a recording');return}
      readings()
    }else if(page==='locks')locks.draw()
    else if(family()==='mode')memory()
    else ray()
    const j=readIndex()
    $('Time').max=max;$('Time').value=j
    $('Start').disabled=$('Prev').disabled=j<=0
    $('End').disabled=$('Next').disabled=j>=max
  }
  function download(){
    if(!dataset||loading)return
    pause()
    const matrix=page==='matrix'
    const extra=matrix?['raw','filtered','pair'].flatMap(group=>Array.from({length:9},(_,i)=>['re','im'].map(k=>group+'_'+(1+Math.floor(i/3))+(1+i%3)+'_'+k)).flat()):[]
    const fields=Object.keys(dataset)
    const values=Object.values(meta)
    const header=['view',...Object.keys(meta),'sample',...(observer()?['time','velocity']:[]),...fields,...extra]
    const rows=[header.join(',')]
    for(let j=0;j<=max;j++){
      const data=[page,...values,j]
      if(observer())data.push(j*rec.trace.params.dt,rec.trace.series.v[j])
      for(const key of fields)data.push(dataset[key][j])
      if(matrix){
        const o=rec.trace.omega,M=matrices(o[j],o[j+1],eta(),channels(),isSector())
        for(const key of ['raw','filtered','pair'])data.push(...(M?.[key]?.flat()??Array(18).fill(null)))
      }
      rows.push(data.join(','))
    }
    const link=document.createElement('a')
    link.href=URL.createObjectURL(new Blob([rows.join('\r\n')],{type:'text/csv'}))
    link.download='Flow_'+page+'_'+(observer()?'seed'+meta.seed+'_eta'+meta.eta:page==='locks'?meta.convention+'_'+meta.path:family())+'.csv'
    link.click();setTimeout(()=>URL.revokeObjectURL(link.href),2000)
  }
  $('Source').onchange=()=>recording($('Source').value)
  $('Tabs').onclick=e=>{if(e.target.dataset.flow)show(e.target.dataset.flow)}
  $('Go').onclick=()=>{
    if(page==='locks'){
      const point=locks.read()
      if(!point.modal)return
      mode={a:point.a,rho:0,gamma:-1,x0:1,m0:0}
      idx.mode=4;$('Preset').value='custom';sync();show('modes')
      return
    }
    show(page==='matrix'?'interference':page==='interference'?'matrix':page==='closure'?(family()==='mode'?'modes':'dual'):'closure')
  }
  $('Family').onchange=()=>show('closure')
  $('Eta').oninput=$('Eta').onchange=$('Filter').onchange=()=>{apply();render()}
  $('Zero').onclick=()=>{$('Eta').value=0;$('Eta').oninput()}
  $('One').onclick=()=>{$('Eta').value=100;$('Eta').oninput()}
  for(const id of ['Basis','Compare','Window','Plot'])$(id).onchange=()=>{focus={};render()}
  $('Hit').onclick=()=>seek(events.hit)
  $('PairEnd').onclick=()=>seek(events.end)
  $('Preset').onchange=()=>{setMode($('Preset').value);focus={};render()}
  $('Ray').onchange=()=>{setRay($('Ray').value);focus={};render()}
  function setGain(value){adjust('gamma',value);sync()}
  $('Gold').onclick=()=>setGain(closures(mode).gold)
  $('Edge').onclick=()=>setGain(closures(mode).edge)
  $('GoldenRay').onclick=()=>{
    if(dual.b===0){notice('Set transport b above zero to define a slope.');return}
    adjust('d',phi*dual.b);sync()
  }
  $('Reverse').onclick=()=>{adjust('lambda',-dual.lambda);sync()}
  $('Reset').onclick=()=>{
    pause();focus={}
    if(observer()){
      $('Filter').value='sector';$('Eta').value=0;$('Plot').value='zoom'
      $('Window').value=15;$('Compare').value='raw';$('Basis').value='modes'
      if(rec)idx.obs=rec.index
      apply()
    }else if(page==='locks')locks.reset()
    else if(family()==='mode'){setMode('pair');idx.mode=4}
    else{setRay('mix');idx.dual=45}
    render()
  }
  $('Time').oninput=()=>seek(+$('Time').value)
  $('Prev').onclick=()=>{pause();seek(readIndex()-1)}
  $('Next').onclick=()=>{pause();seek(readIndex()+1)}
  $('Start').onclick=()=>{pause();seek(0)}
  $('End').onclick=()=>{pause();seek(max)}
  $('Play').onclick=()=>{
    if(timer)return pause()
    if(readIndex()===max)seek(0)
    txt('Play','Ⅱ')
    timer=setInterval(()=>{seek(readIndex()+1);if(readIndex()>=max)pause()},family()==='mode'?190:90)
  }
  $('CSV').onclick=download
  $('About').onclick=()=>{pause();$('Methods').showModal();$('Methods').scrollTop=0}
  $('Close').onclick=()=>$('Methods').close()
  new ResizeObserver(render).observe($('Stage'))
  new ResizeObserver(render).observe($('Bottom'))
  document.querySelector('[data-tab=flow]').disabled=false
  return {pause,lockParams:()=>locks.read(),open(view){show(view||page)},setLockB:value=>locks.setB(value),attach(s){
    attached=s
    const o=$('Source').querySelector('[value=sims]')
    o.disabled=false;o.textContent='SIMS · seed '+s.trace.params.seed
    $('Source').value='sims'
    page='interference';recording('sims')
  }}
}

// Independent experiment. The timeline steps through a control parameter,
// never through a recorded triad. Cache the sweep while the cursor moves.
function lockExperiment({parameter,render,notice,pause,changeIndex,current,plot}){
  const fields=[['A','Baseline A',1.05,8],['B','Baseline B',-11,11]]
  $('LockParams').innerHTML=fields.map(parameter).join('')
  for(const [k] of fields)$('N'+k).previousElementSibling.textContent=k
  let A=Math.PI,B=Math.E,sign=1,sweep,frame=0,rotation=0
  const read=()=>sweep.points[current()]
  const angle=x=>x==null?'—':fmt(x,5)+'°'
  const path=()=>$('Path').value
  const paper=()=>sign===-1
  function sync(){
    for(const [k] of fields)$('N'+k).value=$('R'+k).value=k==='A'?A:B
    $('Scan').setAttribute('aria-pressed',String(!paper()))
    $('Paper').setAttribute('aria-pressed',String(paper()))
    sweep=lockSweep(A,B,sign,path())
  }
  function reset(){
    A=Math.PI;B=Math.E;sign=1
    $('LockPreset').value='original';$('LockPlot').value='angles'
    $('Path').value='b';$('Ghost').checked=true;changeIndex(100);sync()
  }
  function revise(j=current()){
    pause();changeIndex(j);sync();render()
  }
  for(const [k] of fields){
    const input=$('N'+k),range=$('R'+k)
    const update=el=>{
      if(!el.checkValidity()){notice(el.validationMessage);sync();return}
      if(k==='A')A=el.valueAsNumber
      else B=el.valueAsNumber
      $('LockPreset').value='custom'
      revise()
    }
    input.onchange=()=>update(input)
    range.oninput=()=>update(range)
  }
  $('LockPreset').onchange=()=>{
    const crossing=$('LockPreset').value==='cross'
    A=Math.PI;B=crossing?A+1-.05:Math.E
    $('Path').value='b';$('LockPlot').value=crossing?'radial':'angles'
    revise(crossing?50:100)
  }
  $('Path').onchange=()=>{
    if(path()==='fixed')$('LockPlot').value='slopes'
    revise()
  }
  $('LockPlot').onchange=()=>{changeIndex(current());render()}
  $('Baseline').onclick=()=>revise(0)
  $('Control').onclick=()=>revise(100)
  const jumps=$('Checkpoints').querySelectorAll('button')
  for(const button of jumps)button.onclick=()=>revise(+button.dataset.jump)
  $('Ghost').onchange=render
  function paint(){
    lockPortrait($('Top'),read(),paper(),$('Ghost').checked,rotation,()=>turnTo(-sign))
  }
  function stopTurn(){
    if(frame){cancelAnimationFrame(frame);frame=0;rotation=0;paint()}
  }
  function turnTo(s){
    if(sign===s)return
    pause();sign=s;sync()
    if(!read().modal||matchMedia('(prefers-reduced-motion: reduce)').matches){render();return}
    const start=performance.now()
    rotation=sign*Math.PI/2
    function tick(now){
      const t=Math.max(0,Math.min(1,(now-start)/460))
      rotation=sign*Math.PI/2*(1-t*t*(3-2*t))
      frame=t<1?requestAnimationFrame(tick):0
      paint()
    }
    frame=requestAnimationFrame(tick);render()
  }
  $('Scan').onclick=()=>turnTo(1)
  $('Paper').onclick=()=>turnTo(-1)
  sync()
  function draw(){
    const j=current(),p=read(),s=sweep.series,unit=p.region==='unit',missing=!p.modal
    const delta='δ '+s.delta[j].toFixed(3),plotName=$('LockPlot').value
    txt('Status',missing?'Excluded · 0/0':unit?'Unit circle':'Split radii')
    txt('Index',delta);$('Time').setAttribute('aria-valuetext',delta)
    txt('Title',paper()?'Paper · +Bx²':'Scan · −Bx²')
    txt('Heading','Lock readings')
    $('Go').disabled=missing
    $('Checkpoints').hidden=!sweep.hasArchive
    $('Control').textContent=sweep.hasArchive?'Sweep end':'δ = 0.100'
    for(const button of jumps)button.setAttribute('aria-pressed',String(j===+button.dataset.jump))
    txt('PathHint',path()==='fixed'?'A increases by δ. B follows A to hold the angle fixed.':
      path()==='anti'?'Increase A and decrease B by the same δ.':'Increase B by δ while keeping A fixed.')
    $('Keys').innerHTML=missing?'<span>'+dot(pink)+'Excluded</span>':
      '<span>'+dot(teal)+'Pair 1</span><span>'+dot(warm)+'Pair 2</span>'+
      ($('Ghost').checked?'<span class="flOther">◇ '+(paper()?'Scan':'Paper')+'</span>':'')
    paint()
    txt('Caption',missing?'At |B| = A + 1 the numerator and denominator both vanish. Step past this point to see the radii split.':
      unit?'Opposite points share a square. Click a dial to turn the locks by 90° and the squares by 180°.':
      'Reciprocal radii on the '+p.region+' axis. Dashed circles mark radius 1. The slope estimate requires unit radius.')
    let html=sub('First-quadrant angle')+main(missing?'Excluded':angle(s.theta_deg[j]))+
      row('Baseline',angle(s.theta_deg[0]))+row('Change Δθ',angle(s.change_deg[j]),warm)
    if(missing)html+=note('No minus lock exists at this crossing.')
    else if(unit)html+=row('Radius','1.000000')+row('Radial drift','0')
    else html+=row('Outer radius',fmt(p.outer,6))+row('Inner radius',fmt(p.inner,6))+
      row('Outer drift',fmt(s.outer_drift[j],6))+row('Inner drift',fmt(s.inner_drift[j],6))
    html+=sub('Stiffness · |f′|')+row('S₊ at x = 1',fmt(p.plus,6))+
      row(unit?'S₋':'S₋ outer',fmt(p.minus,6))+row('Rebuilt θ',angle(s.estimate_deg[j]),teal)+
      row('Error · rad',fmt(p.error,6))+note(unit?'θ = arcsin √(8 / (S₊ S₋))':'Reconstruction needs four unit roots.')
    if(sweep.hasArchive)html+=sub('Saved control')+
      (s.logged_theta_deg[j]==null?note('Select a saved δ to compare its original log slopes.'):
        row('θ from logs',angle(s.logged_theta_deg[j]),teal)+row('Error · rad',fmt(s.logged_error_rad[j],6)))
    html+=sub('Squared locks')+row('Control A',fmt(p.A,6))+row('Control B',fmt(p.B,6))
    if(p.modal){
      const c=paper()&&unit?[warm,teal]:[teal,warm]
      html+=row('λ₁',rootLabel(p.squares[0]),c[0])+row('λ₂',rootLabel(p.squares[1]),c[1])+
        row('Mode a',fmt(p.a,7))+note('ρ = 0   ·   γ = −1   ·   '+p.modal.stability)
    }
    $('Stats').innerHTML=html
    const metadata={convention:paper()?'paper':'scan',path:path(),baseline_A:A,baseline_B:B}
    const options={sampleLabel:i=>'δ '+s.delta[i].toFixed(3),
      labels:($('Bottom').clientWidth<460?[0,25,50,75,100]:[0,20,40,60,80,100]).map(i=>[i,s.delta[i].toFixed(3)]),
      markers:sweep.points.flatMap((p,i)=>p.modal?[]:[[i,pink]])}
    let keys,title,lowZero=false
    if(plotName==='radial'){
      title='Radial drift vs δ';lowZero=true
      keys=[['outer_drift','Outer',teal],['inner_drift','Inner',warm]]
      options.dash='inner_drift'
    }else if(plotName==='slopes'){
      title='Stiffness vs δ'
      keys=[['S_plus','S₊ real',blue],['S_minus_outer','S₋ outer',teal]]
    }else if(plotName==='estimate'||s.theta_deg[0]==null){
      title='Angle (°) vs δ'
      keys=[['theta_deg','From roots',teal],['estimate_deg','From slopes',warm]]
      options.dash='estimate_deg'
    }else{
      title='Angle change (°) vs δ'
      keys=[['b_only_deg','B only',teal],['antisym_deg','Antisymmetric',warm]]
      if(path()==='fixed')keys.push(['change_deg','Fixed ratio',blue])
    }
    const values=keys.flatMap(([k])=>s[k]).filter(Number.isFinite)
    let lo=values.length?Math.min(...values):0,hi=values.length?Math.max(...values):1
    const pad=Math.max(.001,(hi-lo)*.12)
    plot(s,metadata,title,keys,[lowZero?0:lo-pad,hi+pad],options)
  }
  return {read,reset,draw,stopTurn,setB(value){
    reset();B=value;$('LockPreset').value='custom';changeIndex(0);sync()
  }}
}
