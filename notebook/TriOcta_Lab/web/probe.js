import * as draw from './probe-plots.js'
import {measure} from './probe-math.js'
const {fmt,pct,colors,denom}=draw
const $=id=>document.getElementById('pb'+id)
const set=(id,value)=>$(id).textContent=value
const row=(name,v)=>'<div class="row">'+name+'<b>'+v+'</b></div>'
const block=(title,s)=>'<section><h3>'+title+'</h3>'+s+'</section>'
const note=s=>'<small>'+s+'</small>'
const big=s=>'<div class="reading">'+s+'</div>'
const dot=c=>'<i style="background:'+c+'"></i>'
const count=x=>x.toLocaleString('en-US')
const reasons=['No reset','Stage change','Z turn','Stage + turn']
const steps=v=>v<0?'—':'+'+v
const pos=(a,k)=>[0,1,2].map(j=>fmt(a[k+j],4)).join('  ')
const deg=a=>Number.isFinite(a)?fmt((a+360)%360,1)+'°':'—'
function csv(file,header,rows){
  const parts=[header.join(',')+'\r\n']
  let chunk=''
  for(const r of rows){
    chunk+=r.map(v=>typeof v==='number'&&!Number.isFinite(v)?'':v).join(',')+'\r\n'
    if(chunk.length>500000){parts.push(chunk);chunk=''}
  }
  const a=document.createElement('a')
  a.href=URL.createObjectURL(new Blob([...parts,chunk],{type:'text/csv;charset=utf-8'}))
  a.download='probe-'+file+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),5000)
}
export function threeBody({api,notice,components}){
  const root=document.getElementById('probe'),source=document.getElementById('obsSource')
  const camera={az:-.57,el:.47}
  let view='compass',run,id,data,at=770,lag=0,study,anchor=0,trial,index=0
  let worker,stamp=0,timer=0,upper,lower,drag,failed=false,autoRelease=location.hash==='#retention'
  const releasing=()=>view==='release'
  const visible=()=>!root.hidden&&!document.getElementById('observations').hidden
  const ready=()=>!!data&&!failed&&root.getAttribute('aria-busy')==='false'
  const active=()=>data.worlds[+$('World').value]
  const cursor=()=>releasing()?index:at
  const first=()=>releasing()?0:1
  const last=()=>releasing()?(trial.exit>0?trial.exit-1:trial.steps):data.s.n-1
  const currentSource=()=>$('Source').value==='live'?id:'january'
  function pause(){if(timer)cancelAnimationFrame(timer);timer=0;set('Play','▶')}
  function busy(yes,msg=''){
    root.setAttribute('aria-busy',String(yes))
    for(const k of ['Save','Report','Fine','Components','Release','Study','Original','Run','Trial','PrevEvent','NextEvent','Step','On','Clean','Last','Exit','Loss','Return'])$(k).disabled=yes||failed
    $('Wait').hidden=!yes&&!failed
    set('Wait',msg)
  }
  function begin(msg){
    pause();worker?.terminate();worker=null;failed=false
    busy(true,msg);return ++stamp
  }
  function failure(e){
    worker?.terminate();worker=null
    failed=true;busy(false,e.message);$('Run').disabled=false;notice(e.message)
  }
  function job(gen,message,done){
    worker=new Worker('/probe-worker.js',{type:'module'})
    worker.onerror=e=>{if(gen===stamp)failure(Error(e.message||'Could not read the receiver.'))}
    worker.onmessage=({data:r})=>{
      if(stamp!==gen)return
      worker.terminate();worker=null
      if(r.error){failure(Error(r.error));return}
      busy(false);done(r)
    }
    worker.postMessage(message,message.buf?[message.buf]:[])
  }
  function nav(id,i,available=i>0){
    const b=$(id);b.disabled=!available
    b.querySelector('b').textContent=available?(releasing()?'+':'#')+i:'—'
  }
  function jumps(){
    const {s,worlds:[,g]}=data
    nav('On',s.on);nav('Last',s.end);nav('Exit',g.exit);nav('Clean',data.clean)
    $('Release').disabled=!data.safe
    $('Step').max=s.n-1
    $('PrevEvent').disabled=at<=1||!s.last[at-1]
    $('NextEvent').disabled=at>=s.end
  }
  function configure(){
    const live=$('Source').value==='live',max=live?run.series.t.length-1:59999
    $('Build').hidden=$('Source').value==='archive'
    $('N').max=max;$('N').value=Math.min(1200,max)
    $('After').value=live?1:400
    $('Turn').value=15;$('Floor').value='1e-10';$('Wall').value='fold';$('G').value=1;$('Sub').value='2'
  }
  async function load(step){
    if(!$('Build').hidden&&!$('Build').reportValidity())return
    const original=$('Source').value==='archive',name=currentSource(),january=name==='january'
    const p={n:+$('N').value+1,after:+$('After').value,G:+$('G').value,turn:+$('Turn').value,
      floor:+$('Floor').value,sub:+$('Sub').value,wall:$('Wall').value}
    const gen=begin(original?'Reading both January recordings…':'Replaying the saved core into two receivers…')
    data=study=trial=null;anchor=lag=0;$('Prep').value='fixed'
    if(releasing())view='compass'
    set('Results','');set('Info','Loading…');set('Badge','');set('Note','')
    $('Build').hidden=original
    const title=original?'January archive':january?'New · January':'New · Observatory'
    source.textContent=title
    try{
      const buf=await api('api/probe',{source:name})
      if(gen!==stamp)return
      job(gen,{buf,january,original,p},r=>{
        data={...r,name,title}
        const {s,worlds:[,g]}=data
        data.safe=s.last[g.exit?g.exit-1:s.n-1]
        data.clean=s.cause.findIndex((cause,i)=>cause&&(!s.on||i>=s.on)&&(!g.exit||i<g.exit)&&g.err[i]<=10)
        at=Math.min(s.n-1,Math.max(1,step??(data.safe||1)))
        $('Anchor').max=g.exit?g.exit-1:s.n-1
        set('Info',original?'Seed 1234 · 59,999 steps · single fold. The original box fails at #773.':
          'Seed '+(january?1234:run.params.seed)+' · '+count(s.n-1)+' steps · '+(r.p.wall==='fold'?'repeated reflection':'single fold')+' · ×'+r.p.sub+' · G '+r.p.G+'.')
        mode(view)
        if(autoRelease){autoRelease=false;release(data.safe)}
      })
    }catch(e){if(gen===stamp)failure(e)}
  }
  function mode(next){
    if(!ready())return
    pause()
    if(next==='release'&&!study){release(data.safe);return}
    view=next;root.dataset.view=view
    const rel=releasing()
    for(const b of $('Views').children){
      b.classList.toggle('on',b.dataset.probe===view)
      b.setAttribute('aria-pressed',String(b.dataset.probe===view))
    }
    $('Nav').hidden=rel;$('Experiment').hidden=!rel
    $('Build').hidden=rel||data.original
    $('Overlay').hidden=view!=='compass';$('Trail').hidden=view!=='pair';$('Lag').hidden=$('Metric').hidden=view!=='response'
    $('Graph').value=({pair:'extent',gate:'norm',compass:'err',response:'mag',release:'delta'})[view]
    for(const opt of $('Graph').options)opt.disabled=rel&&['dv','norm','turn'].includes(opt.value)
    $('Zoom').value=rel?'7':view==='gate'?'120':view==='pair'?'24':'120'
    if(rel){
      $('Anchor').value=anchor
      $('PrepLabel').hidden=!data.original
      $('Prep').value=study.prepared?'history':'fixed'
      $('Horizon').value=trial.steps
      set('AnchorInfo','Step '+anchor+' · target '+data.s.q[anchor]%4+' · G '+trial.G+' for this trace.')
    }
    set('Report',rel?'Refinement table ↓':'Response table ↓')
    set('Heading',({compass:'Receiver',gate:'Gate details',pair:'Body positions',response:'Response',release:'Retention'})[view])
    $('Results').scrollTop=0
    render()
  }
  function selectTrial(k){
    pause()
    trial=study.trials[k]??(k===study.trials.length?study.control:study.once)
    $('Trial').value=k
    index=Math.min(index,last())
    set('AnchorInfo','Step '+anchor+' · target '+trial.q%4+' · G '+trial.G+' for this trace.')
    render()
  }
  function release(i){
    if(!ready())return
    const {s,p,worlds:[,g]}=data
    if(!Number.isInteger(i)||!s.cause[i]||g.exit&&i>=g.exit){
      notice('Select a reset before the first box failure.');return
    }
    if(data.original&&$('Prep').value==='history'&&i<s.on){
      notice('For a release before gravity starts, select Saved release state.');return
    }
    const gen=begin('Releasing the gravity receiver · testing 11 time steps…')
    const cfg={initial:g.path.slice(18*i,18*i+18),q:s.q[i],dt:s.t[1]-s.t[0],G:s.on&&i>=s.on?p.G:0,steps:+$('Horizon').value}
    if(data.original&&$('Prep').value==='history'){
      cfg.prepare={start:g.path.slice(18*(s.on-1),18*s.on),sectors:s.q.slice(s.on,i+1)}
    }
    job(gen,{study:cfg},r=>{
      study=r;anchor=i;index=0;trial=r.trials.at(-1)
      $('Trial').innerHTML=[...r.trials.map(t=>'Repeated · ×'+t.sub),'Coast · G = 0','Single fold · ×1'].map((x,k)=>'<option value="'+k+'">'+x+'</option>').join('')
      $('Trial').value=r.trials.length-1
      mode('release')
    })
  }
  function jump(i,stop=true){
    if(!ready())return
    if(stop)pause()
    const n=Math.max(first(),Math.min(last(),i))
    if(releasing())index=n;else at=n
    render()
  }
  function play(){
    if(timer){pause();return}
    if(!ready())return
    if(cursor()===last())jump(first())
    let start=performance.now()
    set('Play','Ⅱ')
    function frame(now){
      const rate=+$('Rate').value,n=Math.floor((now-start)*rate/1000)
      if(n){jump(cursor()+n,false);start+=n*1000/rate}
      if(cursor()===last())pause()
      else timer=requestAnimationFrame(frame)
    }
    timer=requestAnimationFrame(frame)
  }
  function trace(){
    const {s,p}=data,k=$('Graph').value,rel=releasing()
    const core=['turn','norm'].includes(k)
    const both=!rel&&!core
    const [lo,hi]=draw.range(last()+1,cursor(),+$('Zoom').value,first())
    if(k==='delta'&&rel){
      const n=trial.sub
      const pick=draw.trace($('Bottom'),[[trial.fine,'#63dfca']],index*n,lo*n,hi*n,'delta',[-15,15],0,trial)
      lower=x=>Math.round(pick(x)/n)
      $('Legend').innerHTML=dot('#f487a4')+'Loss　'+dot('#9cafff')+'Return　·　±15°　·　Elapsed time'
      return
    }
    const guides={err:[10],delta:[-15,15],norm:[p.floor],extent:[1],turn:[p.turn]}[k]||[]
    const lines=rel?[[trial.trace[k],'#63dfca']]:core?[[s[k],'#63dfca']]:[[data.worlds[0][k],'#9cafff'],[data.worlds[1][k],'#62e2cd']]
    const stop=both?data.worlds[1].exit:0
    lower=draw.trace($('Bottom'),lines,cursor(),lo,hi,k,guides,stop)
    $('Legend').innerHTML=(both?dot('#9cafff')+'Free　'+dot('#62e2cd')+'Gravity':rel?'Lag from release':'Source step')+
      ({err:' · 10°',mag:'',delta:' · ±15°',extent:' · wall at 1',dv:' · max |Δv|',turn:' · '+p.turn+'°',norm:' · log₁₀'}[k])
  }
  function render(){
    if(!visible()||!ready())return
    const {s,p,worlds:[f,g]}=data,rel=releasing(),w=active(),i=cursor()
    const lastReset=s.last[at],q=s.q[lastReset],m=measure(w.path,at*18,q)
    const invalid=!rel&&(view==='pair'?g:w).exit&&at>=(view==='pair'?g:w).exit
    const name=w===g?'Gravity':'Free'
    source.textContent=data.title+'  ·  '+count(s.resets)+' resets  ·  Δt '+fmt(s.t[1]-s.t[0])
    source.title=data.name
    $('Badge').classList.toggle('alert',!!invalid);$('Note').classList.toggle('alert',!!invalid)
    set('Badge',invalid?'After box failure':rel?'No new resets':view==='pair'?'Shared clock':name+' · '+(w===g&&s.on&&at>=s.on?'on':'coast'))
    $('Slider').min=first();$('Slider').max=last();$('Slider').value=i
    $('Prev').disabled=i===first();$('Next').disabled=i===last()
    set('Tag',rel?'Lag '+i:'#'+i)
    set('Time',rel?'Δt '+fmt(i*trial.dt):'t '+fmt(s.t[at]))
    if(document.activeElement!==$('Step'))$('Step').value=at
    upper=null
    if(rel){
      nav('Loss',trial.loss,trial.loss>=0);nav('Return',trial.back,trial.back>=0)
      renderRelease();trace();return
    }
    jumps()
    const hit=s.cause[at],phase=s.on&&at>=s.on
    const eventLabel=hit?'Reset '+s.count[at]+' · '+reasons[hit]:lastReset?'Last reset #'+lastReset+' · +'+(at-lastReset):'Initial direction'
    const summary=block('Source · q '+s.q[at],row('Reset',hit?reasons[hit]:'No')+row('Cycle stage',s.stage[at])+
        row('Previous ‖Z‖',fmt(s.norm[at-1]))+row('Current ‖Z‖',fmt(s.norm[at]))+row('Turn',s.eligible[at]?fmt(s.turn[at],2)+'°':'Masked'))
    const exitWarning=invalid?block('Outside the box','<span class="pbBad">Excluded from response</span>'+note('Raw values are preserved. The failed path is excluded from the first escape onward.')):''
    let content='',hint=''
    if(view==='compass'){
      set('Title',eventLabel+' · q '+q)
      draw.compass($('Top'),q,m,$('Overlay').value)
      hint=$('Overlay').value==='body'?'Gold letters mark targets · A mint · B blue · C violet':'Gold · assigned triangle     /     Mint · recorded headings     /     H₃ dial · four orientations'
      content=block('Orientation · q mod 4',big(m.cls<0?'Unresolved':m.cls===q%4?'Match':'Miss')+
        row('Target / read',q%4+' / '+(m.cls<0?'—':m.cls))+row('Margin',fmt(m.gap,5))+row('Angle offset',fmt(m.delta,2)+'°')+
        row('Three-way error',fmt(m.err,2)+'°')+row('All within 10°',m.err<=10?'Yes':'No'))+
        block('Assigned → received',m.angles.map((a,b)=>row(dot(colors[b])+'ABC'[b],deg(30*q+120*b)+' → '+deg(a))).join('')+
        row('Own direction',m.hits+' / 3')+row('Six / twelve rays',m.six+' / '+m.twelve)+row('3D match',m.space+' / 3'))+
        summary+responseSummary(w)
    }else if(view==='gate'){
      set('Title',eventLabel)
      upper=draw.gates($('Top'),s,at,+$('Zoom').value,p)
      hint='Z norm · log₁₀     /     Pink dashes · thresholds     /     Gaps · angle unavailable'
      content=block('Trigger',big(reasons[hit])+note(!s.eligible[at]?'Turn unavailable. '+(s.norm[at-1]<p.floor?'Previous':'Current')+' Z is below '+fmt(p.floor)+'. Stage changes still apply.':'Turn must exceed '+p.turn+'°. Both adjacent norms qualify.'))+
        summary+block('Components',row('Chiral',fmt(s.C[at]))+row('Macro',fmt(s.M[at]))+row('J',fmt(s.J[at])))+
        block('History',row('Resets so far',s.count[at])+row('Reset steps',s.resets)+row('No reset',s.n-1-s.resets)+row('Gravity begins',s.on?'#'+s.on:'Never'))
    }else if(view==='pair'){
      set('Title',eventLabel)
      draw.pair($('Top'),data,at,camera,+$('Trail').value)
      hint=invalid?'Off-box bodies are omitted from the cubes. See the coordinates and exported trace.':'Drag to orbit both boxes · arrows show direction · A mint · B blue · C violet'
      content=[f,g].map((a,j)=>block(j?'Gravity · '+(phase?'active':'waiting'):'Free',row('Max |coordinate|',fmt(a.extent[at]))+
        colors.map((u,b)=>'<small>'+dot(u)+'ABC'[b]+'  ·  x   y   z</small><div class="pbXYZ">'+pos(a.path,at*18+6*b)+'</div>').join('')+
        row('Max |Δv|',fmt(a.dv[at])))).join('')+summary
    }else{
      const k=$('Metric').value
      $('Lag').value=lag
      set('Title','Lag from reset · '+name)
      upper=draw.response($('Top'),w.lag,k,lag)
      const group=w.lag[lag],n=denom(group,k)
      hint='n = eligible triples · click a lag to inspect its first example · missing bars mean no observations'
      content=responseSummary(w)+block('Lag +'+lag,big(pct(group[k],n))+row('Eligible triples',group.n)+row('Hits / eligible',group[k]+' / '+n)+
        note(n?'Ends at the next reset, first box failure or recording end.':'No eligible observations at this lag.'))+
        block('Eligibility',row('First escape',w.exit?'#'+w.exit:'None')+row('Unresolved at +0',w.lag[0].ambiguous)+note(w===g?'Only resets with gravity enabled are counted.':'All free resets are counted.'))+summary
    }
    set('Note',hint)
    $('Results').innerHTML=exitWarning+content
    trace()
  }

  function responseSummary(w){
    const g=w.lag[0],n=g.n
    return block((w===data.worlds[1]?'Gravity':'Free')+' · reset response',row('Orientation',g.correct+' / '+n)+row('All three',g.shape+' / '+n)+row('Own heading',pct(g.hits,n*3))+row('Six rays',pct(g.six,n*3))+row('Twelve rays',pct(g.twelve,n*3))+row('Assigned · 3D',pct(g.space,n*3)))
  }
  function renderRelease(){
    const r=trial,t=r.trace,i=index
    upper=draw.retention($('Top'),study,r,i)
    set('Title','Released at #'+anchor+' · q '+r.q+' · target '+r.q%4)
    set('Note',(study.prepared?'Recomputed from #399':'Fixed release state')+' · select a row · fine loss in model units · miss on the original clock')
    const state=!t.match[i]?(i===0?'Initial miss':'Miss'):r.firstFine>=0&&i>r.firstFine?'Reacquired':'Retained'
    $('Return').firstChild.nodeValue=r.loss===0?'First match':'First return'
    $('Results').innerHTML=block('Original orientation',big(state)+row('Read / target',(t.cls[i]<0?'—':t.cls[i])+' / '+r.q%4)+
      row('|H₃|',fmt(t.mag[i],5))+row('Angle offset',fmt(t.delta[i],3)+'°')+row('Shape error',fmt(t.err[i],2)+'°'))+
      block('First loss · model time',big(r.firstFine<0?'No miss':r.firstFine===0?'No initial match':fmt(r.firstFine*r.dt,6))+
      row(r.firstFine===0?'Fine acquisition':'Fine return',r.fineReturn<0?'—':fmt(r.fineReturn*r.dt,6))+
      note('Measured at substeps. Earlier crossings between samples remain possible.')+
      row('Substep Δt',fmt(r.dt/r.sub,8))+row('First miss',steps(r.loss))+row(r.loss===0?'First match':'First return',steps(r.back))+
      row('Box failure',steps(r.exit))+note(r.exit>=0?'Trace stopped before escape.':r.loss<0?'Still matching at the observation horizon.':'A later return does not extend the first interval.'))+
      block('Saved start controls',row('External G',r.G)+row('Wall',r.wall==='once'?'Single fold':'Repeated')+
       row('Coast first miss',steps(study.control.loss))+row('Single fold miss',steps(study.once.loss))+
       row('Single fold exit',steps(study.once.exit))+note(study.prepared?'Refinement rows recompute resets from #400. Controls use the saved release state.':'All branches start at the same post-reset state. Coast sets G to zero.'))
  }
  function save(report){
    if(!ready())return
    pause()
    const {s,name,original,p,worlds}=data
    const meta={source:name,original,after:p.after,G:p.G,sub:p.sub,wall:p.wall,turn_deg:p.turn,norm_floor:p.floor,source_dt:s.t[1]-s.t[0],last_step:s.n-1}
    const header=Object.keys(meta),values=Object.values(meta)
    const coords=Array.from({length:3},(_,b)=>['x','y','z','vx','vy','vz'].map(k=>'ABC'[b]+'_'+k)).flat()
    if(releasing()){
      const r=trial
      const heading=[...header,'release','q','release_G','release_sub','release_wall','horizon','branch','start_step']
      const row=(t,k)=>[...values,anchor,t.q,t.G,t.sub,t.wall,t.steps,k<study.trials.length?'refine':k===study.trials.length?'coast':'once',study.prepared&&k<study.trials.length?399:anchor]
      if(report==='fine'){
        const prefix=row(r,$('Trial').selectedIndex)
        function* samples(){
          for(let i=0;i<=last()*r.sub;i++)yield [...prefix,i,i*r.dt/r.sub,r.fine[i],Number(i%r.sub===0)]
        }
        csv('substeps',[...heading,'substep','elapsed','signed_offset_deg','on_source_tick'],samples())
      }else if(report)csv('retention', [...heading,'first_miss_lag','first_return_lag','first_miss_time_fine','first_return_time_fine','box_exit_lag'],
        study.summary.map((t,k)=>[...row(t,k),t.loss<0?null:t.loss,t.back<0?null:t.back,t.firstFine<0?null:t.firstFine*t.dt,t.fineReturn<0?null:t.fineReturn*t.dt,t.exit<0?null:t.exit]))
      else csv('release-trace',[...heading,'lag','elapsed',...Object.keys(r.trace),...coords],
        Array.from({length:last()+1},(_,i)=>[...row(r,$('Trial').selectedIndex),i,i*r.dt,...Object.values(r.trace).map(a=>a[i]),...r.path.subarray(18*i,18*i+18)]))
    }else if(report){
      csv('response',[...header,'world','lag',...Object.keys(worlds[0].lag[0]),'first_escape'],
        worlds.flatMap((w,j)=>w.lag.map((g,i)=>[...values,j?'gravity':'free',i,...Object.values(g),w.exit||null])))
    }else{
      function* rows(){
        for(let i=1;i<s.n;i++)for(let k=0;k<2;k++){
          const w=worlds[k],q=s.q[s.last[i]],m=measure(w.path,i*18,q)
          yield [...values,k?'gravity':'free',i,s.t[i],s.stage[i],s.q[i],s.norm[i-1],s.norm[i],s.turn[i],s.cause[i],s.count[i],s.last[i],q,k&&s.on&&i>=s.on?1:0,
            w.exit&&i>=w.exit?0:1,w.extent[i],w.dv[i],m.cls,m.mag,m.gap,m.delta,m.err,m.six,m.twelve,m.hits,m.space,...w.path.subarray(i*18,i*18+18)]
        }
      }
      csv('paired',[...header,'world','step','time','stage','sector','prev_norm','norm','turn','cause','count','last_reset','target_q','gravity_active','valid','extent','max_dv','class','magnitude','margin','offset_deg','error_deg','six','twelve','hits','space',...coords],rows())
    }
  }
  $('Source').onchange=()=>{configure();load()}
  $('Build').onsubmit=e=>{e.preventDefault();load()}
  $('Build').oninput=()=>set('Info','Changed settings · run the pair to apply.')
  $('Reset').onclick=()=>{
    $('Source').value='archive';$('World').value='1';$('Overlay').selectedIndex=$('Metric').selectedIndex=0
    $('Horizon').value=120;view='compass';camera.az=-.57;camera.el=.47;configure();load()
  }
  for(const b of $('Views').children)b.onclick=()=>mode(b.dataset.probe)
  $('On').onclick=()=>jump(data.s.on)
  $('Lag').onchange=()=>{
    lag=Math.min(120,Math.max(0,Math.round(+$('Lag').value)))
    if(!ready())return
    const g=active().lag[lag]
    if(g.n)jump(g.first);else render()
  }
  $('Clean').onclick=()=>jump(data.clean)
  $('Last').onclick=()=>jump(data.s.end)
  $('Exit').onclick=()=>jump(data.worlds[1].exit)
  $('Components').onclick=()=>components({source:data.name==='january'?'january':'live',at})
  $('Release').onclick=()=>{$('Prep').value='fixed';release(data.safe)}
  $('Study').onclick=()=>{if($('Anchor').reportValidity())release(+$('Anchor').value)}
  $('Trial').onchange=()=>selectTrial($('Trial').selectedIndex)
  $('Original').onclick=()=>{at=anchor;$('World').value='1';mode('compass')}
  $('Loss').onclick=()=>jump(trial.loss)
  $('Return').onclick=()=>jump(trial.back)
  $('PrevEvent').onclick=()=>jump(data.s.last[at-1])
  $('NextEvent').onclick=()=>jump(data.s.cause.findIndex((v,i)=>i>at&&v))
  $('Step').onchange=()=>{if($('Step').reportValidity())jump(+$('Step').value);else $('Step').value=at}
  $('Slider').oninput=()=>jump(+$('Slider').value)
  $('Prev').onclick=()=>jump(cursor()-1)
  $('Next').onclick=()=>jump(cursor()+1)
  $('Play').onclick=play
  $('Save').onclick=()=>save(false);$('Report').onclick=()=>save(true)
  $('Fine').onclick=()=>save('fine')
  $('Help').onclick=()=>{pause();$('Methods').showModal()}
  $('Close').onclick=()=>$('Methods').close()
  for(const key of ['World','Overlay','Metric','Trail','Graph','Zoom'])$(key).onchange=()=>{pause();render()}
  const top=$('Top'),bottom=$('Bottom')
  top.onpointerdown=e=>{
    if(!ready())return
    pause()
    if(view==='pair'){top.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,camera.az,camera.el];return}
    const pick=upper?.(e.offsetX,e.offsetY)
    if(pick==null)return
    if(releasing())selectTrial(pick)
    else if(view==='gate')jump(pick)
    else if(view==='response'){
      lag=pick
      const row=active().lag[lag]
      if(row.n)jump(row.first);else render()
    }
  }
  top.onpointermove=e=>{
    if(!ready()||!drag||!top.hasPointerCapture(e.pointerId))return
    camera.az=drag[2]+(e.clientX-drag[0])*.012
    camera.el=Math.max(-1.48,Math.min(1.48,drag[3]+(e.clientY-drag[1])*.01));render()
  }
  top.onlostpointercapture=()=>{drag=null}
  bottom.onpointerdown=e=>{if(ready()&&lower)jump(lower(e.offsetX))}
  new ResizeObserver(render).observe(root)
  new ResizeObserver(render).observe(top)
  new ResizeObserver(render).observe(bottom)
  return {pause,open(rid,record,link){
    run=record;id=rid
    const live=$('Source').options[2]
    live.disabled=!run||run.series.t.length<2
    if(link){
      if(link.source==='live')$('Source').value='live'
      else if($('Source').value==='live'||link.at>=(data?.s.n||0))$('Source').value='archive'
      view='gate'
    }
    if(live.disabled&&$('Source').value==='live')$('Source').value='archive'
    if(!data||data.name!==currentSource()||failed||link&&link.at>=data.s.n){
      configure()
      if(link&&$('Source').value==='live')$('N').value=Math.max(+$('N').value,link.at)
      load(link?.at);return
    }
    if(link){at=Math.max(1,link.at);mode('gate')}
    else render()
  }}
}
