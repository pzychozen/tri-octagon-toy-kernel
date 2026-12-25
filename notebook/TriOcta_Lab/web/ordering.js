import {timeline,turn,comparison,detail,heat,seedPlot,keys,colors,labels,rules,outcome,val} from './order-plots.js'
const $=id=>document.getElementById('od'+id)
const txt=(id,v)=>$(id).textContent=v
const selected=(el,yes)=>{el.classList.toggle('on',yes);el.setAttribute('aria-pressed',String(yes))}
const row=(name,value)=>'<div class="row">'+name+'<b>'+(value??'—')+'</b></div>'
const group=(title,body)=>'<section><h3>'+title+'</h3>'+body+'</section>'
const big=x=>'<div class="reading">'+x+'</div>'
const dot=k=>'<i style="background:'+colors[k]+'"></i>'
const percent=x=>x==null?'—':Number((100*x).toFixed(2))+'%'
const signed=x=>x==null?'—':(x>0?'+':'')+val(x)
const count=n=>n.toLocaleString('en-US')
const modes=Object.keys(rules)
const options=(id,values)=>$(id).innerHTML=values.map(v=>'<option>'+v+'</option>').join('')
const nums=n=>Array.from({length:n},(_,i)=>i)
const ctrl=i=>({seed:i%8+1,g:[.1,.15,.2][Math.floor(i/24)],k3_scale:[.8,1,1.2][Math.floor(i/8)%3]})
const clip=(v,n)=>Math.max(0,Math.min(v,n-1))
function save(file,head,rows){
  const data=[head,...rows].map(r=>r.join(',')).join('\r\n')
  const a=document.createElement('a')
  a.href=URL.createObjectURL(new Blob([data],{type:'text/csv;charset=utf-8'}))
  a.download='ordering-'+file+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function grid(data){
  const axis=k=>[...new Set(data.cells.map(c=>c[k]))].sort((a,b)=>a-b)
  const e=axis('eps'),k=axis('k3_scale'),g=axis('g')
  const lookup=new Map(data.cells.map(c=>[[c.eps,c.g,c.k3_scale].join(),c]))
  const at=(i,j,z)=>lookup.get([e[i],g[j],k[z]].join())
  return {...data,e,g,k,at}
}
const archiveColumns=['point','eps','g','k3_scale','finite','tJ_defined','tZ_defined','n','J_first','ties','Z_first','p_Z_first','mean_J','mean_Z','mean_delay','cp95_min','cp95_max']
export function ordering({api,notice}){
  const root=document.getElementById('settling'),source=document.getElementById('obsSource')
  let view='timeline',rid,record,data,map,at=0,seed=0,q={g:0,k:0,e:0},timer=0
  let generation=0,wait,upper,lower,groupAll=false
  const atlas=()=>view==='atlas'
  const cell=()=>map.at(q.e,q.g,q.k)
  const step=()=>atlas()?seed:at
  const length=()=>atlas()?32:data?.settings.n||1
  const on=()=>!root.hidden&&!document.getElementById('observations').hidden
  const config=()=>({
    source:$('Source').value==='live'?rid:$('Source').value,
    control:$('G').selectedIndex*24+$('K').selectedIndex*8+$('Seed').selectedIndex,
    method:$('Method').value,pinned:$('Pin').checked,
    window:+$('W').value,hold:+$('H').value,tail:+$('L').value,
    n:$('Source').value==='live'&&+$('N').value===record.series.t.length?null:+$('N').value,
    angle:+$('Angle').value,delta:+$('Delta').value,cohort:true
  })
  function pause(){
    if(timer)cancelAnimationFrame(timer)
    timer=0;txt('Play','▶')
  }
  function busy(v){
    root.setAttribute('aria-busy',String(v))
    for(const key of ['Save','Summary','CohortCSV','Swap'])$(key).disabled=v
  }
  const pending=()=>root.getAttribute('aria-busy')==='true'
  function configUI(){
    const live=$('Source').value!=='control',pinned=$('Pin').checked
    $('Probe').hidden=!live
    $('Control').hidden=live;$('RunDetails').hidden=!live
    $('W').disabled=$('H').disabled=$('L').disabled=!pinned
    const m=$('Method').value
    txt('RuleHint',m==='hold'?'h endpoints strictly below δ. A decision is possible at the end of the hold.':m==='suffix'?'All trailing windows through the end must stay below δ. Hold and tail are unused.':
        'Tail median × 2 + 10⁻²⁰. The final sample is needed to confirm this event.')
    txt('Degrees',signed(+$('Angle').value)+'°')
    for(const b of $('Presets').children)selected(b,+b.dataset.angle===+$('Angle').value)
    const n=+$('N').value
    $('Length').value=Array.from($('Length').options).some(o=>o.value===String(n))?n:'Custom'
  }
  function bounds(max,n){
    $('N').max=max;$('N').value=Math.min(n,max)
    options('Length',[...new Set([150,200,250,300,400,500,600,max].filter(v=>v<=max)),'Custom'])
    configUI()
  }
  function jump(i,stop=true){
    if(stop)pause()
    if(atlas())seed=clip(i,32)
    else at=clip(i,length())
    draw()
  }
  function load(reset=false,delay=0){
    pause();clearTimeout(wait)
    const stamp=++generation
    configUI();busy(true)
    const requestedView=view
    if(delay&&view==='turn'&&data)upper=turn($('Top'),data,at,+$('Angle').value)
    txt('Tag','Reading…')
    wait=setTimeout(async()=>{
      try{
        if(requestedView==='atlas'){
          if(!map){
            const archive=await api('api/order-atlas')
            if(stamp!==generation)return
            map=grid(archive)
            options('Slice',map.g.map(g=>g.toFixed(2)))
            options('Eps',map.e.map(val));options('Scale',map.k.map(val))
            const total=k=>map.cells.reduce((s,c)=>s+c[k],0)
            $('Totals').innerHTML=row('J first',count(total('J_first')))+row('Tie',count(total('ties')))+row('Z first',count(total('Z_first')))+row('Incomplete',total('finite')-total('n'))+row('Nonfinite',count(34848-total('finite')))
          }
        }else{
          const v=await api('api/order',config())
          if(stamp!==generation)return
          data=v
          const p=v.settings
          if(!p.pinned){$('W').value=p.window;$('H').value=p.hold;$('L').value=p.tail}
          if(p.n>v.meta.available)throw Error('Incomplete recording')
          if(reset)at=v.results[p.method].J.event??Math.floor(p.n*.5)
          at=clip(at,p.n)
          const live=v.meta.source!=='control'
          if(live){
            txt('RunDetails','Seed '+v.meta.seed+' · '+v.meta.available+' / '+v.meta.steps+' finite samples · α '+v.meta.z_alpha+' · β '+v.meta.z_beta)
            if(+$('N').max!==v.meta.available)bounds(v.meta.available,p.n)
          }
        }
        busy(false);draw()
      }catch(e){
        if(stamp!==generation)return
        if(requestedView!=='atlas')data=null
        root.setAttribute('aria-busy','false')
        upper=lower=null
        $('Swap').hidden=true
        txt('Tag','Unavailable');txt('Title',e.message);txt('Sub','');txt('Hint','Change the source or reset the view.')
        for(const k of ['Top','Bottom'])$(k).width=$(k).width
        txt('Stats','');txt('Other','');$('Events').hidden=$('Cohort').hidden=true
        notice(e.message)
      }
    },delay)
  }
  function show(next,keep=false){
    pause();view=next;root.dataset.view=view
    for(const b of $('Views').children)selected(b,b.dataset.order===view)
    $('SetupAtlas').hidden=!atlas()
    for(const id of ['SetupSignal','Play','Speed','Chart','Channel'])$(id).hidden=atlas()
    txt('Save',atlas()?'Export all cells ↓':'Export trace ↓')
    txt('Summary',atlas()?'All seed rows ↓':'Detector summary ↓')
    $('Slider').setAttribute('aria-label',atlas()?'Archive seed':'Sample')
    $('Setup').scrollTop=$('Results').scrollTop=0
    if(atlas())txt('ResultTitle','Cell details')
    else{
      if(view==='turn')$('Chart').value='projection'
      else if($('Chart').value==='projection')$('Chart').value='variance'
      txt('ResultTitle','Timing')
    }
    load(!data&&!keep)
  }
  function changeSource(){
    const live=$('Source').value==='live'
    const jan=$('Source').value==='january'
    const n=live?record.series.t.length:jan?60000:600
    bounds(n,live?n:jan?1200:300)
    if(live)txt('RunDetails','Reading shared state…')
    load(true)
  }
  function reset(){
    if(atlas()){
      q={g:0,k:0,e:0};seed=0;$('Metric').value='delay';show(view);return
    }
    for(const k of ['Source','G','K','Seed','Method'])$(k).selectedIndex=0
    $('Angle').value='0';$('Pin').checked=false;$('Delta').value='1e-8';$('Channel').value='J'
    $('Chart').value=view==='turn'?'projection':'variance';groupAll=false
    changeSource()
  }
  function cohortRows(){
    const {settings:p,cohort}=data
    const start=groupAll?0:Math.floor(data.meta.control/24)*24
    return cohort.slice(start,start+(groupAll?72:24)).map((r,j)=>({...ctrl(start+j),...r[p.method]}))
  }
  function summary(){
    const {settings:p,results:r,signals:s}=data
    const a=r[p.method],d=a.delay,k=$('Channel').value,e=a[k]
    const desc=d==null?'Incomplete pair':d<0?'J first':d>0?'Total Z first':'Same step'
    $('Stats').innerHTML=group('Delay · J − Z',big(signed(d))+row(desc,rules[p.method]))+
      group('Current observation',keys.map(key=>row(dot(key)+labels[key],val(s[key][at]))).join(''))
    for(const b of $('Jumps').children){
      const key=b.dataset.key,ev=a[key]
      b.disabled=ev.event==null
      b.querySelector('b').textContent=ev.event==null?ev.reason:val(s.t[ev.event])
      selected(b,key===k)
    }
    $('Confirm').disabled=e.confirm==null
    txt('Confirm',e.confirm==null?'No confirmation':'Confirm '+labels[k]+' · t '+val(s.t[e.confirm]))
    $('Other').innerHTML='<h3>'+labels[k]+' · variance</h3>'+row('At cursor',val(data.curves[k][at]))+row('Threshold',val(e.cut))+
      row('Estimate',e.event==null?'—':'#'+e.event)+row('Confirmed',e.confirm==null?'—':'#'+e.confirm)
    $('Cohort').hidden=!data.cohort
    if(data.cohort){
      const a=cohortRows(),v=a.filter(r=>r.delay!=null),n=v.length
      const js=v.filter(r=>r.delay<0).length,zs=v.filter(r=>r.delay>0).length
      selected($('24'),!groupAll);selected($('72'),groupAll)
      $('Counts').innerHTML=row('J first · tie · Z first',[js,n-js-zs,zs].join(' · '))+row('Eligible',n+' / '+a.length)+
        row('Mean delay',n?signed(v.reduce((x,y)=>x+y.delay,0)/n):'—')
    }
  }
  function renderTrace(){
    if(!data)return
    const {settings:p,meta:m}=data
    const k=$('Channel').value,chart=$('Chart').value
    $('Events').hidden=false
    source.textContent=(m.source==='control'?'036 controls':m.source==='january'?'January probe':'Observatory')+'  ·  seed '+m.seed+'  ·  g '+val(m.g)+'  ·  ε '+val(m.eps)+'  ·  k₃ × '+val(m.k3_scale)
    source.title=m.source
    txt('Tag','#'+at);txt('Title',rules[p.method]+'  ·  '+p.n+' samples')
    txt('Sub','ψ '+signed(p.angle)+'°   Δt '+val(m.dt))
    txt('Index','t '+val(data.signals.t[at]))
    $('Channel').hidden=chart==='projection'
    if(view==='timeline')upper=timeline($('Top'),data,at,k)
    if(view==='turn')upper=turn($('Top'),data,at)
    if(view==='detectors')upper=comparison($('Top'),data,at)
    const example=view==='detectors'&&m.source==='control'&&m.g===.1&&p.n===200&&p.angle===0&&p.method==='v5'&&!groupAll&&
      ((p.window===20&&p.hold===5&&p.tail===50)||(p.window===30&&p.hold===7&&p.tail===60))
    $('Swap').hidden=!example
    if(example){
      const group=cohortRows()
      const count=sign=>group.filter(r=>r.delay!=null&&Math.sign(r.delay)===sign).length
      const next=p.window===30&&p.hold===7&&p.tail===60?'20 / 5 / 50':'30 / 7 / 60'
      txt('Swap','Switch to '+next)
      txt('Hint','Same 24 prefixes   ·   J first '+count(-1)+'   ·   Ties '+count(0)+'   ·   Z first '+count(1))
    }else txt('Hint',view==='timeline'?'Independent vertical scales   ·   ● Estimate   ·   ◆ Confirmation   ·   Click a lane to inspect':
      view==='turn'?'Drag the hand to turn P   ·   Dashed blue is the original phase   ·   Unit radius for nonzero P':
      'Teal · J     /     Amber · Z     /     ● Estimate     /     ◆ Confirmation     /     Select a rule by row')
    lower=detail($('Bottom'),data,at,k,chart)
    $('Legend').innerHTML=chart==='variance'?'log₁₀ ratio · clipped [−6, 12] · dashed 0':
      chart==='projection'?dot('M')+'Im P   '+dot('Z')+'Re P   '+dot('J')+'Jψ':dot(k)+labels[k]+' · raw'
    summary()
  }
  function renderAtlas(){
    if(!map)return
    $('Events').hidden=$('Cohort').hidden=true
    const a=cell(),metric=$('Metric').value,v=a.seeds[seed],out=outcome(v)
    source.textContent='Figure 2  ·  34,848 archived summaries';source.title=map.id
    $('Slice').selectedIndex=q.g;$('GRange').value=q.g;$('Eps').selectedIndex=q.e;$('Scale').selectedIndex=q.k
    txt('Tag','#'+a.point);txt('Title',$('Metric').selectedOptions[0].textContent+'  ·  g '+val(a.g))
    txt('Sub','ε '+val(a.eps)+'   k₃ × '+val(a.k3_scale))
    txt('Index','Seed '+v[0]+' / 32')
    $('Swap').hidden=true
    txt('Hint','Click a cell or use arrow keys   ·   ε increases upward   ·   Hatched cells lack eligible pairs')
    upper=heat($('Top'),map,q,metric)
    lower=seedPlot($('Bottom'),a,seed)
    $('Legend').innerHTML='Time by seed   ·   '+dot('J')+'J   '+dot('Z')+'Z   × nonfinite   ? incomplete'
    $('Stats').innerHTML=group('Mean delay · J − Z',big(signed(a.mean_delay))+row('Mean J',val(a.mean_J))+row('Mean Z',val(a.mean_Z)))+
      group('Outcomes',row('Eligible',a.n+' / 32')+row('J first',a.J_first)+row('Same step',a.ties)+row('Z first',a.Z_first)+row('Incomplete',a.finite-a.n)+row('Nonfinite',32-a.finite))+
      group('Z first · valid pairs',big(percent(a.p_Z_first))+row('95% interval',a.n?percent(a.cp95_min)+' – '+percent(a.cp95_max):'—'))
    $('Other').innerHTML='<h3>Seed '+v[0]+' · '+out+'</h3>'+row('Recorded J',val(v[2]))+row('Recorded Z',val(v[3]))+
      (!v[1]?row('First bad step',v[4])+'<small>Excluded even when times were reported.</small>':row('Delay',out==='Incomplete'?'—':signed(v[2]-v[3])))
  }
  function draw(){
    if(!on()||pending())return
    upper=lower=null
    if(atlas())renderAtlas();else renderTrace()
    $('Slider').value=0;$('Slider').max=length()-1;$('Slider').value=step()
    $('Prev').disabled=step()===0;$('Next').disabled=step()===length()-1
  }
  function play(){
    if(timer){pause();return}
    if(pending()||!data)return
    if(at===length()-1)jump(0)
    txt('Play','Ⅱ')
    let start=performance.now()
    function frame(now){
      const rate=+$('Speed').value,n=Math.floor((now-start)*rate/1000)
      if(n){jump(at+n,false);start+=n*1000/rate}
      if(at===length()-1)pause()
      else timer=requestAnimationFrame(frame)
    }
    timer=requestAnimationFrame(frame)
  }
  function csv(kind){
    if(pending()||!(atlas()?map:data))return
    if(atlas()){
      const meta=['archive_id','point','eps','g','k3_scale']
      if(kind==='trace')save('atlas',['archive_id',...archiveColumns,'incomplete','nonfinite'],map.cells.map(c=>[map.id,...archiveColumns.map(k=>c[k]),c.finite-c.n,32-c.finite]))
      else save('seeds',[...meta,'seed','finite','t_J','t_Z','first_bad_index','outcome'],map.cells.flatMap(c=>c.seeds.map(v=>[map.id,c.point,c.eps,c.g,c.k3_scale,...v,outcome(v)])))
      return
    }
    const {settings:p,meta:m,signals:s,results:r,curves:v}=data
    const meta={...m,...p},head=Object.keys(meta),row=Object.values(meta)
    if(kind==='trace'){
      const cols=Object.keys(s)
      save('trace',['step',...cols,...keys.map(k=>'variance_'+k),...keys.map(k=>'cut_'+k),...head],
        nums(p.n).map(i=>[i,...cols.map(k=>s[k][i]),...keys.map(k=>v[k][i]),...keys.map(k=>r[p.method][k].cut),...row]))
    }else if(kind==='summary'){
      const {method,...params}=meta
      save('detectors',['rule','channel','event','time','confirmation','confirmation_time','threshold','status','delay_J_Z',...Object.keys(params)],
        modes.flatMap(rule=>keys.map(k=>{
          const a=r[rule][k]
          return [rule,k,a.event,s.t[a.event],a.confirm,s.t[a.confirm],a.cut,a.reason||'settled',r[rule].delay,...Object.values(params)]
        })))
    }else{
      save('controls',['seed','g','k3_scale','eps','dt',...keys.map(k=>'time_'+k),'delay_J_Z',...Object.keys(p)],
        cohortRows().map(c=>[c.seed,c.g,c.k3_scale,m.eps,m.dt,...keys.map(k=>s.t[c[k].event]),c.delay,...Object.values(p)]))
    }
  }
  options('Seed',nums(8).map(i=>i+1))
  $('Source').onchange=changeSource
  for(const k of ['G','K','Seed'])$(k).onchange=()=>load(true)
  for(const k of ['W','H','L','N','Delta'])$(k).onchange=()=>{
    if(!$(k).checkValidity()){
      $(k).reportValidity()
      $(k).value=data?.settings[{W:'window',H:'hold',L:'tail',N:'n',Delta:'delta'}[k]]??$(k).defaultValue
      configUI();return
    }
    load(k==='N')
  }
  $('Length').onchange=()=>{
    if($('Length').value==='Custom'){$('N').focus();$('N').select();return}
    $('N').value=$('Length').value;load(true)
  }
  $('Angle').oninput=()=>load(false,60)
  $('Angle').onchange=()=>load()
  for(const b of $('Presets').children)b.onclick=()=>{$('Angle').value=b.dataset.angle;load()}
  for(const k of ['Method','Pin'])$(k).onchange=()=>load()
  for(const b of $('Views').children)b.onclick=()=>show(b.dataset.order)
  for(const k of keys){
    const b=document.createElement('button')
    b.dataset.key=k;b.innerHTML='<span>'+dot(k)+labels[k]+'</span><b></b>'
    b.onclick=()=>{$('Channel').value=k;if($('Chart').value==='projection')$('Chart').value='signal';jump(data.results[data.settings.method][k].event)}
    $('Jumps').append(b)
  }
  $('Confirm').onclick=()=>jump(data.results[data.settings.method][$('Channel').value].confirm)
  for(const k of ['Chart','Channel','Metric'])$(k).onchange=draw
  $('Example').onclick=()=>{
    $('Source').value='control';$('G').selectedIndex=0;$('K').selectedIndex=0;$('Seed').value=3
    $('Angle').value=0;$('Method').value='v5';$('Pin').checked=true
    $('W').value=20;$('H').value=5;$('L').value=50;groupAll=false;bounds(600,200)
    $('Channel').value='J';$('Chart').value='variance'
    at=155;show('detectors')
  }
  $('Swap').onclick=()=>{
    const p=data.settings,back=p.window===30&&p.hold===7&&p.tail===60
    $('Pin').checked=true
    $('W').value=back?20:30;$('H').value=back?5:7;$('L').value=back?50:60
    load()
  }
  $('24').onclick=()=>{groupAll=false;draw()}
  $('72').onclick=()=>{groupAll=true;draw()}
  for(const [id,k] of [['Eps','e'],['Scale','k'],['Slice','g']])$(id).onchange=()=>{q[k]=$(id).selectedIndex;draw()}
  $('GRange').oninput=()=>{q.g=+$('GRange').value;draw()}
  function choose(score,metric){
    if(!map)return
    const a=map.cells.reduce((v,c)=>score(v)>=score(c)?v:c)
    q={e:map.e.indexOf(a.eps),g:map.g.indexOf(a.g),k:map.k.indexOf(a.k3_scale)}
    seed=Math.max(0,a.seeds.findIndex(r=>outcome(r)===({Z_first:'Z first',missing:'Incomplete',finite:'Nonfinite'})[metric]))
    $('Metric').value=metric;draw()
  }
  $('Most').onclick=()=>choose(c=>c.Z_first,'Z_first')
  $('Missing').onclick=()=>choose(c=>c.finite-c.n,'missing')
  $('Mixed').onclick=()=>choose(c=>Math.min(c.finite,32-c.finite),'finite')
  $('Top').onkeydown=e=>{
    if(!atlas()||!map)return
    const delta={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key]
    if(delta){e.preventDefault();q.k=clip(q.k+delta[0],9);q.e=clip(q.e+delta[1],11);draw()}
  }
  function pick(e){
    const isTop=e.target===$('Top'),fn=isTop?upper:lower
    if(!fn||pending()&&!(isTop&&view==='turn'))return
    const a=fn(e.offsetX,e.offsetY)
    if(a==null)return
    if(!isTop){jump(a);return}
    if(atlas()){Object.assign(q,a);draw();return}
    if(a.angle!=null){$('Angle').value=a.angle;load(false,45);return}
    if(a.key){
      $('Channel').value=a.key
      if($('Chart').value==='projection')$('Chart').value='signal'
    }
    if(a.method&&$('Method').value!==a.method){$('Method').value=a.method;at=a.i;load();return}
    jump(a.i)
  }
  for(const id of ['Top','Bottom']){
    const el=$(id)
    el.onpointerdown=e=>{el.setPointerCapture(e.pointerId);if(atlas())el.focus();pick(e)}
    el.onpointermove=e=>{if(el.hasPointerCapture(e.pointerId))pick(e)}
    new ResizeObserver(draw).observe(el)
  }
  $('Play').onclick=play
  $('Next').onclick=()=>jump(step()+1)
  $('Prev').onclick=()=>jump(step()-1)
  $('Slider').oninput=()=>jump(+$('Slider').value)
  $('Save').onclick=()=>csv('trace');$('Summary').onclick=()=>csv('summary')
  $('CohortCSV').onclick=()=>csv('cohort')
  $('Help').onclick=()=>{pause();$('Methods').showModal()}
  $('Close').onclick=()=>$('Methods').close()
  $('Reset').onclick=reset
  bounds(600,300)
  return {pause,cursor:()=>({at,source:$('Source').value}),open(id,run,link){
    const changed=rid!==id
    rid=id;record=run
    $('Source').options[1].disabled=!run||run.series.t.length<2
    if($('Source').options[1].disabled&&$('Source').value==='live')$('Source').value='control'
    if(link){
      $('Source').value=link.source
      const max=link.source==='live'?run.series.t.length:60000
      at=link.at
      $('Angle').value='0';$('Channel').value='Z';$('Chart').value='signal'
      $('Method').value='v5';$('Pin').checked=true
      $('W').value=30;$('H').value=7;$('L').value=60
      bounds(max,Math.max(1200,at+1))
      show('timeline',true);return
    }
    if(changed&&$('Source').value==='live')bounds(run.series.t.length,run.series.t.length)
    show(view)
  }}
}
