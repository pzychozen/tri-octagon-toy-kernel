import {palette} from './scene.js'
import {distribution,lines,quantile,outcome,dots} from './sims-plots.js'
const [teal,warm,blue,pink,ice,violet]=palette
const $=id=>document.getElementById('sm'+id)
const txt=(id,t)=>$(id).textContent=t
const opt=(list,pick,el)=>{el.replaceChildren(...list.map(x=>new Option(x,x)));if(list.includes(pick))el.value=pick}
const fmt=(x,n=4)=>x==null?'—':Math.abs(x)>99999||Math.abs(x)>0&&Math.abs(x)<10**-n?x.toExponential(2):x.toFixed(n)
const pct=x=>x==null?'—':fmt(100*x,2)+'%'
const row=(k,v,c='')=>'<div class="row"><span>'+k+'</span><b style="color:'+c+'">'+v+'</b></div>'
const title=s=>'<h3>'+s+'</h3>',note=s=>'<small>'+s+'</small>'
const dot=c=>'<i style="background:'+c+'"></i>'
const tag=(label,value)=>'<div class="reading">'+value+'</div>'+note(label)
const event=(j,n)=>j<n?'<button data-step="'+j+'">#'+j+' ›</button>':'clear'
const median=a=>quantile(a.filter(Number.isFinite).sort((a,b)=>a-b),.5)
const sumDefs=[['radius_exit','Z radius',warm],['omega_exit','Ω',teal],['observed_exit','|S| intact',violet],['joint_exit','Joint',blue]]
const lowDefs=[['low','Confirmed',pink],['censored','Censored',ice],['radiusLost','Z exit',warm]]
const seedDefs={
 velocity:[[['v','Velocity',teal],['dphi','|Δφ|',warm],['dZ','ΔZ',blue],['corridor','Corridor',pink]],
           [['S','|S|',teal],['center','Center',warm]]],
 alternation:[[['I1','Ch 1',teal],['I2','Ch 2',warm],['I3','Ch 3',blue]],
              [['tv1','One step',teal],['tv2','Two steps',warm]]],
 coherence:[[['S','|S|',teal],['center','Center',warm]],lowDefs]
}
function optical(pre){
  return [[['A1','A · 1',teal],['B1','B · 1',blue],['A15','A · 1.5',warm],['B15','B · 1.5',pink]],
          [['diff1','Δ 1',teal],['mean1','Mean 1',blue],['diff15','Δ 1.5',warm],['mean15','Mean 1.5',pink]]]
    .map(list=>list.map(([k,t,c])=>[pre+k,t,c]))
}
function curves(rows,n){
  const a={}
  for(const [key] of [...sumDefs,...lowDefs]){
    const d=new Int32Array(n+1)
    for(const r of rows){
      const j=key==='low'?r.coherence_exit:
        key==='observed_exit'?Math.min(r.phase_exit,r.coherence_exit):
        key==='censored'?(r.coherence_exit===n?r.phase_exit:n):
        key==='radiusLost'?r.radius_exit:r[key]
      d[j]++
    }
    const survive=key.endsWith('_exit')
    let total=0
    a[key]=Array.from({length:n},(_,j)=>{total+=d[j];return (survive?rows.length-total:total)/rows.length})
  }
  return a
}
// Whole seed profiles are drawn together across g. An empty eligible set is not g=0.
function estimate(groups,h,key,alpha){
  const n=groups[0].length,allowed=Math.floor(n*alpha+1e-9)
  const flags=groups.map(g=>Uint8Array.from(g,r=>r[key]<=h))
  const bound=flags.findLastIndex(f=>f.reduce((s,x)=>s+x,0)<=allowed)
  let state=24,empty=0
  const eligible=[],ids=new Uint32Array(n)
  for(let b=0;b<500;b++){
    for(let j=0;j<n;j++){
      state=(Math.imul(state,1664525)+1013904223)>>>0
      ids[j]=Math.floor(state/4294967296*n)
    }
    let i=flags.length-1
    for(;i>=0;i--){
      let lost=0
      for(let j=0;j<n&&lost<=allowed;j++)lost+=flags[i][ids[j]]
      if(lost<=allowed)break
    }
    if(i<0)empty++
    else eligible.push(groups[i][0].g)
  }
  eligible.sort((a,b)=>a-b)
  return {bound:bound<0?null:groups[bound][0].g,empty,
    p10:eligible[Math.floor((eligible.length-1)*.1)]??null,p90:eligible[Math.ceil((eligible.length-1)*.9)]??null}
}

export function simsLab({api,notice,scan,load,openFlow}){
  const root=document.getElementById('sims')
  let doc,groups,active,chosen,wave,trace,n,dt,horizon,idx,loading=false,serial=0
  let view='ensemble',estimateKey='',bounds,ready=false,focus={},source='archive'
  const lastKey=()=>'last'+$('Theta').value
  const theta=()=>Number($('Theta').value)/10
  const last=()=>chosen[lastKey()]||Math.max(0,Math.min(n,chosen.omega_exit,chosen.radius_exit)-1)
  const seedEnd=()=>Math.max(0,Math.min(n,chosen.omega_exit)-1)
  function busy(on,message){
    loading=on;root.setAttribute('aria-busy',String(on))
    for(const id of ['Load','Last','Export','G','Seed','Eps','Grid','Theta'])$(id).disabled=on
    if(on)txt('Status',message)
  }
  function pick(g,seed){
    const next=groups.find(a=>a[0].g===g)||groups[0]
    if(active!==next){
      active=next;wave=curves(active,n)
      opt(active.map(r=>r.seed),seed,$('Seed'))
    }
    const r=active.find(r=>r.seed===seed)||active[0]
    if(r!==chosen)trace=null
    chosen=r
    $('G').value=r.g;$('Seed').value=r.seed
  }
  async function dataset(eps,g,seed=24,demo='',keep=false){
    for(const name of ['Cut','Dwell'])if(!$(name).reportValidity())return
    const ticket=++serial
    busy(true,'Reading ensemble…')
    try{
      const request={source:$('Source').value,grid:$('Grid').value,eps,cut:+$('Cut').value,dwell:+$('Dwell').value}
      const data=await api('api/sims',request)
      if(ticket!==serial)return
      const changed=!doc||source!==request.source
      source=request.source;doc=data;estimateKey='';trace=null
      n=data.settings.steps;dt=data.settings.dt
      if(changed)horizon=n-1
      $('Time').max=n-1
      $('GridLabel').hidden=!doc.reference
      $('Eps').parentElement.style.gridColumn=doc.reference?'':'1/-1'
      opt(doc.epsilons,doc.eps,$('Eps'))
      const buckets=new Map()
      for(const r of data.rows){
        if(!buckets.has(r.g))buckets.set(r.g,[])
        buckets.get(r.g).push(r)
      }
      groups=[...buckets.values()]
      opt([...buckets.keys()],g,$('G'))
      pick(g,seed)
      if(demo){view=demo;$('Zoom').value='15';$('Light').value='';focus={}}
      busy(false)
      if(view==='ensemble')render()
      else await inspect(keep?'keep':demo==='alternation'?'end':'last')
    }catch(e){
      if(ticket!==serial)return
      busy(false);notice(e.message)
      if(doc){
        $('Source').value=source;$('Eps').value=doc.eps
        $('Grid').value=groups.length===5?'focus':'zoom'
        $('Cut').value=doc.cut;$('Dwell').value=doc.dwell
        render()
      }else txt('Status','Select a source to retry')
    }
  }
  async function inspect(where){
    if(!chosen||loading)return
    idx=where==='end'?seedEnd():where==='last'||idx==null?last():idx
    if(trace)return render()
    const ticket=++serial
    busy(true,'Replaying #'+chosen.seed)
    try{
      const data=await api('api/sims',{source,trace:true,eps:doc.eps,g:chosen.g,seed:chosen.seed})
      if(ticket!==serial)return
      trace=data;busy(false);render()
    }catch(e){
      if(ticket!==serial)return
      view='ensemble';busy(false);notice(e.message);render()
    }
  }
  function mode(name,where){
    if(loading||!chosen)return
    const prior=view
    if(name!==prior)focus={}
    view=name
    if(view==='ensemble')render()
    else inspect(where||(prior==='ensemble'?'last':'keep'))
  }
  function choose(g,seed){
    if(loading)return
    pick(g,seed??chosen.seed)
    if(view==='ensemble')render()
    else inspect('last')
  }
  function seek(j){
    if(!doc||loading)return
    const k=Math.max(0,Math.min(n-1,j))
    if(view==='ensemble')horizon=k
    else idx=k
    render()
  }
  function chart(id,defs,data,j,zoom,limits,opts){
    const legend=$(id==='Top'?'Keys':'Keys2'),only=focus[id]
    legend.innerHTML=defs.map(([k,t,c])=>'<button title="Isolate or restore" class="'+(only&&k!==only?'off':'')+'">'+dot(c)+t+'</button>').join('')
    Array.from(legend.children).forEach((b,i)=>b.onclick=()=>{focus[id]=only===defs[i][0]?null:defs[i][0];render()})
    lines($(id),data,only?defs.filter(d=>d[0]===only):defs,j,zoom,limits,seek,opts)
  }
  function ensemble(){
    const key=lastKey(),coverage=$('Metric').value==='coverage'
    txt('Title',coverage?'Finite Z fraction by g':'Plasticity window by g')
    txt('Sub','Survival · g '+chosen.g)
    txt('Heading','Selected group')
    $('Keys').innerHTML='<span>'+dot(teal)+'Median</span><span>'+dot('#7298ba')+'10–90%</span>'
    const q=distribution($('Top'),groups,active,chosen,key,n,dt,coverage,choose)
    chart('Bottom',sumDefs,wave,horizon,0,[0,1],{steps:true})
    txt('Hint','Click a column to select g or a dot to select a seed. White ring · seed '+chosen.seed+'   /   '+(chosen[key]?'last hit #'+chosen[key]:'no hit'))
    const freq=[0,0,0,0]
    for(const r of active)freq[outcome(r,key,n)]++
    const type=coverage?pct:x=>fmt(x,3)
    const rule=$('Rule').value,alpha=+$('Alpha').value
    const code=[rule,alpha,horizon].join('/')
    if(estimateKey!==code){bounds=estimate(groups,horizon,rule,alpha);estimateKey=code}
    const {bound,empty,p10,p90}=bounds
    const count=k=>Math.round(wave[k][horizon]*active.length)
    const names=['Hit at end','Earlier hit','Ω or Z exit','No hit']
    $('Stats').innerHTML=title('g '+chosen.g+' · '+active.length+' seeds')+
      tag((coverage?'Median coverage':'Median last t')+' · 10–90% '+type(q[0])+' – '+type(q[2]),type(q[1]))+
      '<div class="smStack">'+freq.map((v,i)=>v?'<span style="flex:'+v+';background:'+dots[i]+'"></span>':'').join('')+'</div>'+
      freq.map((v,i)=>row(dot(dots[i])+names[i],v)).join('')+
      title('Through #'+horizon)+sumDefs.map(([k,t,c])=>row(dot(c)+t,count(k)+' / '+active.length)).join('')+
      row('Low |S| confirmed',count('low'))+spellCounts(horizon)+row('Phase censored',count('censored'))+
      title('Grid boundary')+tag($('Rule').selectedOptions[0].text+' · ≤ '+fmt(alpha*100,0)+'% loss',bound==null?'None':'g '+bound)+
      row('10–90%',p10==null?'—':p10===p90?p10:p10+'–'+p90)+row('No bound',empty+' / 500')+
      note('Paired seed draws. Range uses qualifying draws only.')+
      title('Seed '+chosen.seed)+['08','09'].map(s=>row('Last ≥ 0.'+s[1],chosen['last'+s]?'#'+chosen['last'+s]:'No hit')).join('')
    txt('Last',chosen[key]?'Open #'+chosen.seed+' at last hit ↗':'Inspect #'+chosen.seed+' · no hit ↗')
  }
  function spellCounts(j){
    const initial=active.filter(r=>r.coherence_exit<n&&r.coherence_exit<=j&&r.coherence_exit===doc.dwell-1).length
    return row('Initial / later',initial+' / '+(Math.round(wave.low[j]*active.length)-initial))
  }
  function detail(){
    const a=trace.series,zoom=+$('Zoom').value,pre=$('Light').value
    const alt=view==='alternation',coh=view==='coherence',vel=view==='velocity'
    const [up,down]=view==='optics'?optical(pre):seedDefs[view]
    const marker=chosen[lastKey()]
    const marks=coh?[[chosen.coherence_exit,pink],[chosen.phase_exit,ice],[chosen.radius_exit,warm],[chosen.omega_exit,blue]]:marker?[[marker,ice]]:[]
    const names=vel?['Velocity components','Phase & center power']:alt?['Intensity shares','Total variation']:coh?['Phase coherence','Group · cumulative exits']:['Face powers · y = 0','Signed & mean power']
    txt('Title',names[0]);txt('Sub',names[1]);txt('Heading','Seed '+chosen.seed)
    chart('Top',up,a,idx,zoom,[0,vel?4:1],{markers:marks,level:vel?theta():coh?doc.cut:null})
    chart('Bottom',down,coh?wave:a,idx,coh?0:zoom,[view==='optics'?-1:0,1],{steps:coh,level:vel?.5:null})
    const snip=k=>a[k].slice(Math.max(0,idx-99),idx+1)
    const stat=(k,how=fmt)=>how(a[k][idx])
    const trailing=k=>median(snip(k))
    const hits=chosen['hits'+$('Theta').value]
    let html=title('Sample '+idx+' · t '+fmt(idx*dt,5))
    if(vel){
      txt('Hint','v² = ΔZ² + |Δφ|² + corridor²   ·   Dashed lines mark v = '+theta()+' and center = ½. Values above 4 clip in the chart.')
      html+=tag('Recursive velocity · θ '+theta(),stat('v'))+row('Phase step',stat('dphi'),warm)+row('ΔZ total',stat('dZ'),blue)+row('Corridor',stat('corridor'),pink)
      const energy=['dphi','dZ','corridor'].map(k=>a[k][idx]**2)
      if(a.v[idx]>0)html+='<div class="smStack">'+energy.map((x,i)=>x?'<span style="flex:'+x+';background:'+[warm,blue,pink][i]+'"></span>':'').join('')+'</div>'+note('Share of v² by component')
      html+=row('Center',stat('center'),warm)+row('|S|',stat('S'),teal)+row('Late v median',fmt(chosen.plateau))
    }else if(alt){
      txt('Hint','Large one-step change with small two-step change suggests alternation. Compare adjacent samples using ‹ and ›.')
      html+=['I1','I2','I3'].map((k,i)=>row('Channel '+(i+1),stat(k,pct),palette[i])).join('')+
        row('One step',stat('tv1'),teal)+row('Two steps',stat('tv2'),warm)+title('Trailing change')+
        row('Median · 1',fmt(trailing('tv1'),6))+row('Median · 2',fmt(trailing('tv2'),6))+
        note('Finite changes in the last '+Math.min(100,idx+1)+' samples through #'+idx+'.')+row('|S|',stat('S'))+row('Velocity',stat('v'))
    }else if(coh){
      txt('Hint','Upper plot follows this seed. Lower plot covers all '+active.length+' seeds at g '+chosen.g+' over the full record.')
      const end=chosen.coherence_exit
      html+=tag('Third-harmonic coherence',stat('S'))+row('Rule','< '+doc.cut+' × '+doc.dwell)+
        row('Spell onset',end<n?event(end-doc.dwell+1,n):'—')+
        title('Group through #'+idx)+lowDefs.map(([k,t,c])=>row(t,pct(wave[k][idx]),c)).join('')+spellCounts(idx)+
        note('Censored means phase observation ended before confirmation. Z is tracked independently.')
    }else{
      txt('Hint',pre?'Broadband Y integrates the existing spectrum. Click a label to isolate either face.':'At x = 1.5 both faces coincide at 550 nm. Compare the mean with A − B and channel 1.')
      for(const [k,t] of [['1','1'],['15','1.5']]){
        html+=title('x = '+t+' · '+(pre?'broadband Y':'550 nm'))+
          row('A  /  B',stat(pre+'A'+k,pct)+' / '+stat(pre+'B'+k,pct))+
          row('Signed Δ',fmt(a[pre+'diff'+k][idx],6))+row('Mean',stat(pre+'mean'+k,pct),k==='1'?blue:pink)
      }
      html+=row('Channel 1',stat('I1',pct))
      if(!pre)html+=row('Δmean₁.₅ + ⅔ ΔI₁',fmt(a.reflection_error[idx],6))
    }
    const censor=chosen.phase_exit<n&&chosen.coherence_exit===n
    html+=title('First exits')+row('Ω nonfinite',event(chosen.omega_exit,n))+row('Z radius',event(chosen.radius_exit,n))+
      row('Phase invalid',event(chosen.phase_exit,n))+row('Low |S|',censor?'censored':event(chosen.coherence_exit,n))+
      note('Clear through #'+(n-1)+' unless marked.')+title('Velocity window')+
      row('Hits ≥ '+theta(),hits)+row('Last hit',marker?event(marker,n):'None')+
      note(!hits?'No finite hit was recorded.':marker===n-1?'Still active at the horizon.':chosen.radius_exit===marker+1?'Z radius exits on the next sample.':'Last observed hit over the full record.')
    $('Stats').innerHTML=html
    txt('Last',marker?'Last hit · #'+marker:'Last valid sample')
  }
  function render(){
    if(root.hidden||!chosen||loading)return
    const grid=view==='ensemble'
    if(!grid&&!trace)return
    for(const b of $('Views').children)b.classList.toggle('on',view===b.dataset.sm)
    $('Metric').hidden=!grid;$('Light').hidden=view!=='optics';$('Zoom').hidden=grid;$('Load').hidden=grid
    $('Flow').hidden=grid
    txt('Status',grid?doc.rows.length.toLocaleString('en-US')+' runs':'g '+chosen.g+' · #'+chosen.seed)
    txt('Info',n.toLocaleString('en-US')+' samples · dt '+dt+'\nλ '+doc.settings.lambda_phase+' · k₃ ×'+doc.settings.k3_scale)
    const j=grid?horizon:idx
    $('Time').value=j;txt('Index','#'+j+' · t '+fmt(j*dt,5))
    $('Prev').disabled=j===0;$('Next').disabled=j===n-1
    if(grid)ensemble()
    else detail()
  }
  function download(){
    const grid=view==='ensemble'
    const meta={source,grid:doc.reference?$('Grid').value:'custom',...doc.settings,cut:doc.cut,dwell:doc.dwell,theta:theta()}
    let records
    if(grid){
      Object.assign(meta,{horizon,criterion:$('Rule').value,alpha:+$('Alpha').value,draws:500,...bounds})
      records=doc.rows
    }else{
      Object.assign(meta,chosen)
      const entries=Object.entries(trace.series)
      records=Array.from({length:n},(_,j)=>Object.fromEntries([['step',j],['time',j*dt],...entries.map(([k,a])=>[k,a[j]])]))
    }
    const head=[...Object.keys(meta),...Object.keys(records[0])].join(',')
    const prefix=Object.values(meta).join(',')+','
    const bytes=new Blob([head+'\r\n',records.map(r=>prefix+Object.values(r).join(',')).join('\r\n')],{type:'text/csv'})
    const link=document.createElement('a');link.href=URL.createObjectURL(bytes)
    link.download='SIMS_'+source+'_eps'+doc.eps+(grid?'_'+meta.grid:'_g'+chosen.g+'_seed'+chosen.seed)+'.csv'
    link.click();setTimeout(()=>URL.revokeObjectURL(link.href),2000)
  }
  $('Views').onclick=e=>{if(e.target.dataset.sm)mode(e.target.dataset.sm)}
  $('Source').onchange=()=>{view='ensemble';focus={};dataset()}
  $('Grid').onchange=$('Eps').onchange=()=>dataset(+$('Eps').value,chosen.g,chosen.seed)
  $('G').onchange=$('Seed').onchange=()=>choose(+$('G').value,+$('Seed').value)
  $('Cut').onchange=$('Dwell').onchange=()=>dataset(doc?.eps,chosen?.g,chosen?.seed,'',true)
  $('Time').oninput=()=>seek(+$('Time').value)
  $('Prev').onclick=()=>seek(+$('Time').value-1)
  $('Next').onclick=()=>seek(+$('Time').value+1)
  $('End').onclick=()=>seek(n-1)
  $('Last').onclick=()=>mode(view==='ensemble'?'velocity':view,'last')
  $('Stats').onclick=e=>{if(e.target.dataset.step)seek(+e.target.dataset.step)}
  for(const name of ['Zoom','Metric','Rule','Alpha','Theta'])$(name).onchange=render
  $('Light').onchange=()=>{focus={};render()}
  $('Export').onclick=download
  $('About').onclick=()=>$('Methods').showModal()
  $('Close').onclick=()=>$('Methods').close()
  $('Scan').onclick=scan
  $('Load').onclick=()=>{if(trace)load(trace.params)}
  $('Flow').onclick=()=>{if(trace&&!loading)openFlow({trace,source,index:idx})}
  for(const [s,eps,g,page] of [[24,.0002,.6668,'alternation'],[308,.0005,.667,'velocity'],[1,.0002,.667,'coherence']])$(s).onclick=()=>{
    $('Source').value='archive';$('Grid').value='zoom';$('Theta').value='08'
    dataset(eps,g,s,page)
  }
  new ResizeObserver(render).observe($('Top'))
  return {
    refresh(list){
      const selected=$('Source').value||source
      $('Source').replaceChildren(new Option('January 10 · Reference','archive'),...list.filter(r=>r.key==='sims_ensemble'&&r.status==='complete')
        .map(r=>new Option(r.created.replace('T',' ')+' · '+r.id.slice(-6),r.id)))
      $('Source').value=selected
    },
    open(){if(ready&&!loading){if(doc)render();else dataset()}},
    configure(tool){ready=!!tool;document.querySelector('[data-tab=sims]').disabled=!ready},
    select(id){$('Source').value=id;$('Source').onchange()},
    busy(on){$('Scan').disabled=on}
  }
}
