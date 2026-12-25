import {standard,episode,trace,isolated,orientations,schedule,fields,carriers,modes,features,links,lags} from './portal-gate-math.js'
import {setup,dual,mirrorTimes,startRows,predict,clockArms,poses,wrapped,faceFrames} from './portal-mirror.js'
import {waits,windows,relay,returnRows,spinning} from './portal-return.js'
import {geometry} from './cube-math.js'
import {pen} from './cube-plots.js'
import {chart,teal,blue,gold,muted,pink,seekChart} from './harmonic-plots.js'
import {cubes,faces,matrix,scatter,byIndex} from './portal-gate-plots.js'
import {panelOptions,panelControls,panelData,panelDraw} from './portal-panel-view.js'

export const gateViews={'portal-gate':'Gate replay','gate-carriers':'Carriers','gate-recovery':'Recovery','gate-orientation':'Arrangement','gate-mirrors':'Twin faces','gate-return':'Return trip','gate-panels':'Panel return'}
const $=id=>document.getElementById('pg'+id)
const tile=t=>'<h3>'+t+'</h3>',note=t=>'<p>'+t+'</p>'
const tint=(s,col)=>'<span style="color:'+col+'">'+s+'</span>'
const big=(s,col=teal)=>'<div class="reading" style="color:'+col+'">'+s+'</div>'
const row=(t,x)=>'<div class="row"><span>'+t+'</span><b>'+x+'</b></div>'
const btn=(k,s,v='')=>'<button data-pg="'+k+'" data-v="'+v+'">'+s+'</button>'
const group=s=>'<div class="hgGroup">'+s+'</div>'
const list=a=>Object.fromEntries(a.map(x=>[x,x]))
const choose=(k,t,o,v)=>'<label>'+t+'<select data-pick="'+k+'">'+Object.entries(o).map(([a,b])=>'<option value="'+a+'"'+(a==v?' selected':'')+'>'+b+'</option>').join('')+'</select></label>'
const number=(k,t,x,min,max)=>'<label>'+t+'<input type="number" data-pick="'+k+'" min="'+min+'" max="'+max+'" value="'+x+'"></label>'
const log=x=>Math.log10(Math.max(Math.abs(x),1e-15))
const fmt=x=>x==null?'—':x===0?'0':Math.abs(x)<.0001?x.toExponential(3):Number(x.toPrecision(7)).toString()
const pct=x=>(100*x).toFixed(2)+'%'
const results=r=>row('Correct',r.correct??r.right)+row('Unresolved',r.ties??r.tie)+row('Wrong',r.wrong)
function benchmark(data,group,key){
  const r=data[group].find(a=>a[0]==='HZ'&&a[1]==='phase'&&a[2]===60&&a[3]===key&&a[4]===0)
  return pct((r[5]+r[6]*.5)/(r[5]+r[6]+r[7]))
}
const signs={1:'Positive',[-1]:'Negative'}
const decisions=y=>signs[y]||'Unresolved'
const scenarios={0:'Instant phase · ±0.06',4:'Instant phase · ±0.001',8:'Historical phase · ±0.06',12:'Historical phase · ±0.001',16:'Clamped phase · ±0.06',20:'Clamped norm · ±0.06'}
const routes=['Norm · synchronized','Norm · independent','Block return','Block outward','Phase · clamped','Erase outer angles','Fix return ρ at 0.65','Fix return proximity at 1']
const series=(rows,get,color)=>({color,y:rows.map(get)})
const opt=()=>({...panelOptions,field:'h',ref:0,carrier:'shape',which:'standard',noise:0,residue:0,stage:4096,view:'axis',az:45,
  mirror:20,clock:'ind',control:0,sign:1,sample:410,err:0,case:0,spin:'delay',cal:'HZ',sync:'independent',fresh:false})
const detail=[
  'Inner A writes to outer B through panel 0. The pink segments cross the panel. At the cut, A disappears. Both message signs and the unturned comparison evolve separately.',
  'At the scoring origin, transplant selected parts of B into its unturned twin. The resulting pair evolves freely. This intervention uses a twin for diagnosis.',
  'A local decoder calibrates on 256 paired preparations per protocol. It sees the selected B measurements and current counter residue. Test signs share 512 new starts. Ties earn half credit.',
  'Replay exactly the same delivered gain and force for seven arrangements of B. Compare the phase left by opposite messages after free evolution.',
  'One inner sender. Two outer receivers start at an unknown shared bearing, then evolve separately. Only the present wrapped difference D reaches the decoder.',
  'Both inner faces send the same sign to the corresponding outer faces. After the wait both inner states are replaced. Only outer norm and proximity can cross back. All four accumulators stay at zero.'
]
export function portalGate(root,navigate){
  let F,page=-1,p=standard(),o=opt(),frameData,mir,ret,panels,loading,worker,id=0,version=0,timer=0
  let ticks,index,D={},hits=[],starts,resetRows,prev=''
  function visible(){return page>=0}
  function pause(){clearInterval(timer);timer=0;if($('Play'))$('Play').textContent='▶ Play'}
  function stopWorker(){worker?.terminate();worker=null;id++}
  function close(){
    if(!visible())return
    pause();stopWorker();page=-1;version++
    root.classList.remove('pgLab','hgWorkspace')
  }
  const current=()=>Object.keys(gateViews)[page]
  function mirrorId(){
    return o.control?(o.mirror===4?23:28)+o.control:o.mirror+Object.keys(clockArms).indexOf(o.clock)
  }
  function controls(){
    const setting=(k,t,a)=>choose(k,t,a,p[k]),select=(k,t,a)=>choose(k,t,a,o[k])
    if(page===6)return panelControls(o,{select,number,signs,note,tile})
    const ids={'-1':'Per preparation',0:'0',1:'1',2:'2',3:'3'}
    const sample=number('sample','Held-out pair · 256–767',o.sample,256,767)+select('sign','Signed trial',signs)+
      select('view','Camera',{axis:'Along 0–7',angle:'Oblique',...(page===4?{local:'Outward face frames'}:{})})+group(btn('spin','↶ 15°',-15)+btn('spin','15° ↷',15))
    if(page===4){
      const variants={0:'Mirrored ±0.30',1:'Aligned · 0, 0',2:'Same · +0.30',3:'Reversed ∓0.30',4:'Gate blocked',5:'Identical forces'}
      return select('mirror','Message · sender spread (rad)',scenarios)+
        ([4,20].includes(o.mirror)?select('control','Arrangement / control',variants):'')+
        (o.control?note('Control counters · '+clockArms[mir.archive[mirrorId()].clock]):select('clock','Counters',clockArms))+
        select('err','Independent error σ · rad',Object.fromEntries(mir.levels.map((x,j)=>[j,x?x.toExponential(0):'None'])))+
        select('stage','Show clean triads at',{'-1':'Before write',...Object.fromEntries(mirrorTimes.map(t=>[t,'Cut + '+t]))})+
        sample+note(detail[4])+note('Spread applies to the sender. The common bearing covers the full circle. Errors perturb each receiver independently.')
    }
    if(page===5)return select('case','Protocol',routes)+select('spin','Timing',{delay:'Vary closed interval',center:'Constant · centered',offset:'Constant · half-step offset'})+
      sample+note(detail[5])+tile('Two openings')+note(o.spin==='delay'?
        '28.5°–31.5° out and 88.5°–91.5° back. At 0.5° per update, 113 closed ticks separate them. Other waits vary the time spent between windows. Read the reset pair 256 ticks later.':
        'Each speed applies throughout. The gate is sampled around 30° and 90°. A half-step offset can miss an opening completely. The readout uses 256 free ticks after return.')
    const runs=page===2?select('which','Readout',features)+select('noise','Measurement σ',list([0,1e-12,1e-11,1e-10,1e-9,1e-8,1e-7,.0001]))+
      select('residue','Scatter · B residue',{...ids,'-1':'All residues'}):number('pair',o.fresh?'Fresh pair · 0–511':'Preparation · 0–767',p.pair,0,o.fresh?511:767)+
      (o.fresh?group(btn('standard','Use original starts')):'')
    return (page===1?select('carrier','Intervention',carriers):'')+
      (page!==2?select('field','B measurement',fields):'')+
      (page===0?select('ref','Difference',{0:'Positive − negative',1:'Positive − twin','-1':'Negative − twin'}):'')+
      runs+tile('Write protocol')+setting('message','Message',{phase:'Phase ±0.025 rad',norm:'Norm ±1%'})+
      setting('a','Inner sender A',modes)+setting('b','Outer receiver B',modes)+
      setting('route','Coupling',links)+setting('s','Inner scale',list([.78,.828427,.84,.85,.9,.99]))+
      (!['early','late'].includes(p.route)?setting('width','Sample count',list([1,3,7,15,31,61])):'')+
      setting('beta',page===3?'Source replay preparation β':'Receiver tilt β · rad',list([-.6,-.3,-.1,0,.1,.3,.6]))+
      setting('ac','A counter',ids)+setting('bc','B counter',ids)+
      (page===3?tile('Known bearing archive')+select('cal','Reference protocol',{HZ:'Historical · phase',IZ:'Instant · phase',ZZ:'Clamped · norm'})+select('sync','Reference counters',{independent:'Independent',matched:'Matched'}):'')+
      note(detail[page])
  }
  function update(){
    pause();hits=[];prev=''
    const plan=schedule(F,p)
    D={plan}
    if(page===2){
      ticks=lags
      worker??=new Worker('/portal-gate-worker.js',{type:'module'})
      const request=++id
      worker.onmessage=({data:d})=>{
        if(page!==2||d.id!==id)return
        if(d.result)D.batch=d.result
        D.status=d.error||('Computing '+(d.progress||0)+'%')
        draw()
      }
      worker.onerror=()=>{if(page===2&&id===request){D.status='Worker failed · reset to retry';draw()}}
      D.status='Preparing 768 pairs…'
      worker.postMessage({p,plan,starts:frameData.pairs.slice(0,256).concat(frameData.fresh),which:o.which,noise:o.noise,seed:42,id:request})
    }else if(page<4){
      const row=(o.fresh?frameData.fresh:frameData.pairs)[p.pair]
      const E=episode(F,p,row,page===3?4096:256)
      D.E=E;D.delta=trace(E,o.ref)
      if(page===0)ticks=E.cases[0].rows.map((_,i)=>i-plan.n)
      if(page===1){
        ticks=lags
        D.series=Object.fromEntries(Object.keys(carriers).map(key=>[key,isolated(E,key)]))
      }
      if(page===3){
        ticks=mirrorTimes
        D.angles=orientations(E)
        D.registration=frameData.registration.filter(x=>x.condition===o.cal&&x.clock===o.sync)
      }
    }else if(page===4){
      ticks=mir.levels
      D.cfg=mir.archive[mirrorId()]
      D.plan=schedule(F,standard())
      const prep=setup(D.cfg,starts[o.sample])
      D.initial={left:prep.one,right:prep.two}
      D.trial=dual(prep,D.cfg,D.plan,o.sign,true)
      D.error=mir.levels[o.err]*(starts[o.sample].u-starts[o.sample].v)
      D.seed=mir.seed
    }else if(page===6){
      D=panelData(F,o,panels);ticks=D.ticks
    }else{
      D.cfg=ret.archive[o.case];D.seed=ret.seed
      if(o.spin==='delay'){
        ticks=waits;D.plan=windows(F)
        D.trial=relay(resetRows[o.sample],D.plan,o.sign,D.cfg.cfg,true)
      }else{
        ticks=ret.speeds
        D.points=D.cfg.constant.filter(q=>o.spin==='offset'?q.offset!==0:q.offset===0)
        D.plan=D.points.map(q=>spinning(F,q.speed,q.offset))
        D.trial=D.plan.map(t=>relay(resetRows[o.sample],t,o.sign,D.cfg.cfg,true,[t.wait??0])[0])
      }
    }
    if(index==null||index>=ticks.length)index=[Math.min(plan.n-1,Math.floor(plan.n/2)),4,4,8,o.err,D.points?3:9,D.noisy?3:2][page]
    if(page===4)index=o.err
  }
  function draw(){
    if(!visible()||!$('A')||root.hidden||root.closest('main').hidden)return
    const a=$('A'),b=$('B'),v=ticks[index],q=D.plan
    let stats='',heads=[],read=String(v)
    const key=o.field,colors=(a,b)=>tint(a,teal)+'  ·  '+tint(b,gold)
    const scoreNote=note('512 fresh paired starts · 1,024 trials. Unresolved signs receive half credit. Calibration uses 256 separate pairs.')
    if(page===0){
      const E=D.E,theta=index<q.n?q.steps[index].theta:q.steps.at(-1).theta+(q.deg||.5)
      const r=E.cases[2].rows[index],input=E.cases[2].inputs[index],step=q.steps[index]
      const status=!r.a?'Disconnected':step?.enabled?'Writing':'Blocked'
      cubes(a,F,p.s,theta,r.a,r.b,o.az)
      const xs=ticks.map((_,i)=>i)
      const shade=q.steps.filter(s=>s.enabled).map(s=>[s.i,s.i+1,'#62e4cc25'])
      chart(pen(b),xs,[series(D.delta,r=>log(r[key]),teal)],{cursor:index,marker:true,lo:-15,hi:1,shade})
      heads=['Inner → outer  ·  + trial',status+'  ·  '+theta.toFixed(2)+'°','log₁₀ |Δ|  ·  '+fields[key],'Update  /  shaded write']
      read=v<0?'#'+index:'+'+v
      stats=tile('Connection')+big(status,r.a?gold:teal)+row('Enabled ticks',q.count+' / '+q.n)+row('Panel 0 · flags',step?.flags[0].join(', ')||'—')+
        row('A removed at',q.stop)+row('Scoring origin',q.n)+row('Gain · +',fmt(input?.gain))+row('Force · +',fmt(input?.force))+
        tile('B · '+fields[key])+big(fmt(D.delta[index][key]))+row('Positive',r.b[key].toPrecision(13))+row('Unturned',E.cases[1].rows[index].b[key].toPrecision(13))+
        row('Negative',E.cases[0].rows[index].b[key].toPrecision(13))+tile('Receiver · +')+
        Object.keys(fields).map(k=>row(fields[k],fmt(r.b[k]))).join('')+note('The pose freezes at the cut. The lower plot uses update numbers from the start. Zero is drawn at −15.')+note(detail[0])
    }
    if(page===1){
      const selected=o.carrier,ids=Object.keys(carriers)
      const ranked=ids.map(id=>[carriers[id],D.series[id][v][key],id]).sort((x,y)=>Math.abs(y[1])-Math.abs(x[1]))
      const n=Math.min(19,Math.max(5,Math.floor((a.clientHeight-30)/15)))
      hits=ranked.slice(0,n)
      if(!hits.some(r=>r[2]===selected))hits[n-1]=ranked.find(r=>r[2]===selected)
      matrix(a,hits,selected)
      chart(pen(b),D.series.whole.map((_,i)=>i),['whole',selected].map((id,i)=>series(D.series[id],r=>log(r[key]),i?teal:gold)),{cursor:v,marker:true,lo:-15,hi:1})
      heads=['Largest gaps  ·  '+fields[key],'|Δ|  ·  log scale  /  click a row','log₁₀ |Δ|  ·  free ticks',colors('Selected','Intact')]
      stats=tile(carriers[selected])+big(fmt(D.series[selected][v][key]))+row('Intact B',fmt(D.series.whole[v][key]))+
        row('Free ticks',v)+note(detail[1])+tile('Signed Δ · all 19')+ranked.map(([name,x,id])=>row(name,tint(fmt(x),id===selected?teal:muted))).join('')+note('A floor of 10⁻¹⁵ applies to the plots only.')
    }
    if(page===2){
      heads=['Fresh B  ·  h × v',colors('Positive','')+tint('Negative',pink),'Accuracy  ·  free ticks','Counter-conditioned']
      if(!D.batch){
        for(const cv of [a,b]){const P=pen(cv);P.label(D.status,[P.w/2,P.h/2],teal)}
        stats=tile('Running locally')+note(D.status)
      }else{
        const batch=D.batch,r=batch[index]
        hits=scatter(a,r.points,o.residue)
        byIndex(b,lags,[series(batch,x=>x.accuracy,teal),series(batch,()=>.5,muted)],index,{percent:true,lo:0,hi:1})
        stats=tile('B only · '+v+' free ticks')+big(pct(r.accuracy))+results(r)+row('95% bound',pct(r.lo)+' – '+pct(r.hi))+
          row('Enabled updates',q.count)+note(detail[2])+tile('Inspect a preparation')+
          note('Click a point to replay the clean preparation. The scatter uses raw h and v. Its filter only affects the display. The score uses all residues and the selected noisy measurements.')+
          tile('Original H → Z · phase, +60')+row('Local · clean',benchmark(frameData,'local','standard'))+
          row('Linear · clean',benchmark(frameData,'linear','B'))+row('Free copy',benchmark(frameData,'linear','saved_free'))+
          row('Twin assisted',benchmark(frameData,'linear','twin'))+note('Reference values use the original seven writes and zero tilt. The twin is excluded from the live decoder.')
      }
    }
    if(page===3){
      const metric=D.angles.map(x=>x.points[index][key]),peak=Math.max(...metric.map(Math.abs)),scale=peak?10**Math.floor(Math.log10(peak)):1
      const limit=peak?peak/scale:1
      chart(pen(a),D.angles.map(x=>x.beta),[{color:teal,y:metric.map(x=>x/scale)}],{digits:1,dots:true,lo:-limit,hi:limit})
      const groups=[.3,0].map(t=>D.registration.filter(x=>+x.tilt===t))
      byIndex(b,groups[0].map(x=>Number(x.preparation_sd).toExponential(0).replace('0e+0','0')),[series(groups[1],x=>+x.accuracy,gold),series(groups[0],x=>+x.accuracy,teal)],null,{percent:true,lo:0,hi:1})
      heads=['Δ '+fields[key]+'  ×  '+fmt(scale),'Tilt β (rad)  ·  +'+v,'Archive  ·  bearing error σ',colors('β 0.3','Aligned')]
      stats=tile('Same applied inputs')+big('+'+v+' ticks')+D.angles.map((x,i)=>row('β '+x.beta,fmt(metric[i]))).join('')+
        note(detail[3])+tile('Separate archive · +256')+row('Protocol',o.cal+' · '+o.sync)+row('β 0.3 · clean',pct(+groups[0][0].accuracy))+
        row('Aligned · clean',pct(+groups[1][0].accuracy))+note('The lower panel assumes a known reference bearing, then adds preparation error. It is independent of the upper live replay.')+group(btn('go','Try twin faces ↗','gate-mirrors'))
    }
    if(page===4){
      const cfg=D.cfg,m=cfg.measurements.at(-1),r=m.noise[index]
      const state=o.stage===-1?D.initial:D.trial.states[mirrorTimes.indexOf(o.stage)]
      const x=wrapped(D.trial.phases.at(-1)+D.error),prediction=predict(x,m.rule)
      faces(a,F,30,o.az,o.view,[[state.left,state.right]])
      byIndex(b,ticks.map(z=>z?z.toExponential(0):'0'),[series(ticks,()=>m.shared.accuracy,gold),series(m.noise,t=>t.accuracy,teal)],index,{percent:true,lo:0,hi:1})
      heads=['Opposing faces  ·  '+(o.stage===-1?'before write':'+'+o.stage),colors('6 5 3','1 2 4'),'σ at +4,096  ·  radians',colors('Independent','Shared')]
      read=v?v.toExponential(0):'Clean'
      stats=tile('Current D only · +4,096')+big(pct(r.accuracy))+results(r)+row('Shared error',pct(m.shared.accuracy))+row('Clean midpoint',pct(m.simple.accuracy))+row('Label control',pct(m.shuffled.accuracy))+
        row('Median signed gap',fmt(m.gap))+tile('Pair '+o.sample+' · '+signs[o.sign])+row('D (rad)',x.toPrecision(11))+row('Decoded',decisions(prediction))+
        row('Layout',poses[cfg.pose])+row('Both accumulators','0')+scoreNote+
        tile('Axis 0–7')+note('Opposite vertices map by v ↔ 7 − v. In the shared view this gives a half-turn. In outward face frames it gives (x, y) ↦ (x, −y). In the mirrored setup we reflect offsets once about a shared bearing, then release both triads.')+
        note('The display shows clean oscillators. The independent error is applied to D by rotational equivariance. Shared error cancels. No counter, twin or saved angle enters the interval rule.')+group(btn('go','Test a return ↗','gate-return'))
    }
    if(page===5){
      const ms=D.points||D.cfg.measurements,m=ms[index],trial=D.trial[index]
      faces(a,F,90,o.az,o.view,[trial.outerStates,trial.final])
      byIndex(b,ticks.map(z=>z===1024?'1k':z===4096?'4k':z),[series(ms,x=>x.outer.accuracy,teal),series(ms,x=>x.inner.accuracy,gold)],index,{percent:true,lo:0,hi:1})
      heads=['Four triads  ·  0–7','Before return  /  +256 after',D.points?'Readout vs ° per tick':'Readout vs closed ticks',colors('Outer','Reset inner')]
      if(D.points)read=v+'°'
      stats=tile('Inner recovery · '+(m.wait==null?'missed':'wait '+m.wait))+big(pct(m.inner.accuracy),gold)+results(m.inner)+row('At return close',pct(m.close.accuracy))+row('Outer retained',pct(m.outer.accuracy))+
        (D.points?row('Ticks per window',m.count)+row('Repeat · frozen rule',pct(m.inner.frozen.accuracy))+
          row('Repeat · σ 10⁻¹¹ rad',pct(m.jitter[1])):'')+
        tile('Portal availability')+row('Median |ΔD outer|',fmt(m.gap))+row('Max |Δρ|',fmt(m.rho))+row('Max |Δproximity|',fmt(m.prox))+row('Max |ΔD inner|',fmt(m.peak))+
        note('Maxima compare signs across fresh pairs. Portal scalars are measured before any block or substitution. At 113 ticks the standard spin reaches the next opening.')+
        tile('Pair '+o.sample+' · '+signs[o.sign])+row('Outer decision',decisions(predict(trial.outer,m.outer.rule)))+row('Inner decision',decisions(predict(trial.inner,m.inner.rule)))+
        note('The outer view precedes any angle erasure. The inner view follows a full reset, the return window and 256 free ticks.')+
        (D.points?note('The repeat uses another 512 preparations and the same decision rule. σ adds independent errors to the two reset bearings.'):'')+scoreNote
    }
    if(page===6){
      const out=panelDraw(F,o,D,index,a,b,{tile,big,row,pct,note,results,decisions,colors})
      stats=out.stats;heads=out.heads;read=out.read
    }
    if(prev!==stats){$('Stats').innerHTML=stats;prev=stats}
    heads.forEach((t,j)=>{if($('H'+j).innerHTML!==t)$('H'+j).innerHTML=t})
    $('Seek').value=index;$('Read').textContent=read
    root.querySelectorAll('[data-pg=stop]').forEach(x=>x.classList.toggle('picked',+x.dataset.v===index))
    root.querySelector('[data-pg=export]').disabled=page===2&&!D.batch
  }
  function seek(i){
    index=Math.min(ticks.length-1,Math.max(0,Math.round(i)))
    if(page===4){
      o.err=index
      D.error=ticks[index]*(starts[o.sample].u-starts[o.sample].v)
      root.querySelector('[data-pick=err]').value=index
    }
    draw()
  }
  function save(){
    pause()
    const data={observer:current(),protocol:page<4?p:D.cfg,settings:o,ticks,index,data:D}
    if(page>=4)data.frames=geometry(F,'contact',.84,page===4?30:90,.5).layers.map(faceFrames)
    if(page===2)data.starts=frameData.pairs.slice(0,256).concat(frameData.fresh)
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([JSON.stringify(data)],{type:'application/json'}))
    a.download='042-044-'+current()+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1800)
  }
  function action(e){
    const b=e.target.closest('[data-pg]')
    if(!b)return
    const k=b.dataset.pg,v=b.dataset.v
    if(k==='play'){
      if(timer)return pause()
      if(index===ticks.length-1)seek(0)
      $('Play').textContent='Ⅱ Pause'
      timer=setInterval(()=>{
        if(root.hidden||root.closest('main').hidden||document.hidden||index===ticks.length-1)return pause()
        seek(index+1)
      },page===0?65:640)
      return
    }
    pause()
    if(k==='go'){
      if(Object.hasOwn(gateViews,v))return open(F,v)
      return navigate(v)
    }
    if(k==='reset'){o=opt();p=standard();index=null;stopWorker();return build()}
    if(k==='standard'){o.fresh=false;p.pair=410;return build()}
    if(k==='step')return seek(index+Number(v))
    if(k==='stop')return seek(+v)
    if(k==='spin'){o.az=(o.az+Number(v)+360)%360;return draw()}
    if(k==='export')return save()
  }
  function change(e){
    const el=e.target,k=el.dataset.pick
    if(!k)return
    const obj=Object.hasOwn(p,k)?p:o
    if(el.type==='number'&&(!el.checkValidity()||!el.value)){el.value=obj[k];return}
    obj[k]=typeof obj[k]==='number'?+el.value:el.value
    if(k==='mirror')o.control=0
    if(k==='port'||k==='experiment'||k==='plot'){
      if(!['native','p1'].includes(o.port))o.experiment='clean'
      if(o.port!=='p1'||o.experiment!=='clean')o.plot='delay'
      if(k==='plot'||index>=3&&o.plot==='delay')index=null
    }
    if(k==='view'||k==='residue'||k==='stage')return draw()
    if(k==='err'){pause();return seek(o.err)}
    if(k==='width'||k==='route'||k==='spin')index=null
    build()
  }
  function build(){
    const scroll=root.querySelector('.cuSide .scroller')?.scrollTop||0
    update()
    const top=Object.entries(gateViews).map(([k,t])=>'<button data-pg="go" data-v="'+k+'" class="'+(k===current()?'on':'')+'">'+t+'</button>').join('')
    const stops=page===0?[0,Math.floor(D.plan.n/2),D.plan.n,D.plan.n+16,D.plan.n+60,D.plan.n+128,D.plan.n+256]:
      ticks.map((_,i)=>i)
    const mark=i=>page===0?(i===D.plan.n?'Origin':ticks[i]<0?'#'+i:'+'+ticks[i]):page===4||D.noisy?(i?ticks[i].toExponential(0):'Clean'):ticks[i]
    root.innerHTML='<div class="cuTop"><div class="modes">'+btn('go','← Cubes','cube')+top+'</div>'+group(btn('go','Portal 042','portal')+btn('export','Export JSON ↓'))+'</div>'+
      '<section class="panel cuSide"><div class="subhead"><h2>'+gateViews[current()]+'</h2>'+btn('reset','Reset')+'</div><div class="scroller">'+controls()+'</div></section>'+
      '<section class="hgMiddle">'+['A','B'].map((k,i)=>'<section class="panel hgPlot"><div class="bar"><b id="pgH'+2*i+'"></b><span id="pgH'+(2*i+1)+'"></span></div><div><canvas id="pg'+k+'" aria-label="'+gateViews[current()]+(i?' comparison':' observation')+'"></canvas></div></section>').join('')+
      '<div class="hgTransport">'+group('<button data-pg="play" id="pgPlay">▶ Play</button>'+btn('step','‹',-1)+btn('step','›',1)+'<input aria-label="Checkpoint" type="range" id="pgSeek" min="0" step="1" max="'+(ticks.length-1)+'"><output id="pgRead"></output>')+
      group([...new Set(stops)].map(i=>btn('stop',mark(i),i)).join(''))+'</div></section>'+
      '<aside class="panel cuSide"><div class="subhead"><h2>Measurements</h2><small>Isolated</small></div><div id="pgStats" class="scroller"></div></aside>'
    root.querySelector('.cuSide .scroller').scrollTop=scroll
    for(const child of root.children){child.onclick=action;child.onchange=change}
    $('Seek').oninput=e=>{pause();seek(+e.target.value)}
    $('B').onclick=e=>{
      pause()
      if(page===3)return
      if(page===1){
        const x=seekChart(e,0,256)
        return seek(lags.reduce((j,v,i)=>Math.abs(v-x)<Math.abs(lags[j]-x)?i:j,0))
      }
      seek(seekChart(e,0,ticks.length-1))
    }
    $('A').onclick=e=>{
      pause()
      if(page===1){
        const hit=hits[Math.floor((e.offsetY-6)*hits.length/($('A').clientHeight-30))]
        if(hit){o.carrier=hit[2];root.querySelector('[data-pick=carrier]').value=o.carrier;draw()}
      }
      if(page===2&&hits.length){
        const dist=h=>Math.hypot(h.x-e.offsetX,h.y-e.offsetY)
        const point=hits.reduce((x,y)=>dist(x)<dist(y)?x:y)
        if(dist(point)>16)return
        p.pair=point.p.pair-256;o.fresh=true;o.field='v';o.ref=0
        return open(F,'portal-gate',D.plan.n+ticks[index])
      }
    }
    if([0,4,5].includes(page)){
      let drag=null
      $('A').style.cursor='grab'
      $('A').onpointerdown=e=>{drag=[e.clientX,o.az];e.target.setPointerCapture(e.pointerId)}
      $('A').onpointermove=e=>{if(drag){o.az=drag[1]+(e.clientX-drag[0])*.55;draw()}}
      $('A').onlostpointercapture=()=>{drag=null}
    }
    draw()
  }
  async function open(frame,view,cursor=null){
    pause();stopWorker();const generation=++version
    F=frame;page=Object.keys(gateViews).indexOf(view);index=cursor
    document.getElementById('obsSource').textContent='042 × 043 × 044 · Isolated'
    root.classList.add('hgWorkspace','pgLab')
    root.innerHTML='<p class="panel hgStatus">Loading local portal experiments…</p>'
    try{
      loading??=Promise.all(['gate','mirror','return'].map(async file=>{
        const response=await fetch('/portal-'+file+'-data.json')
        if(!response.ok)throw Error('Missing '+file+' archive')
        return response.json()
      }))
      ;[frameData,mir,ret]=await loading
      if(view==='gate-panels'&&!panels){
        const response=await fetch('/portal-panel-data.json')
        if(!response.ok)throw Error('Panel archive unavailable')
        panels=await response.json()
      }
      if(version!==generation)return
      starts??=startRows(mir.seed);resetRows??=returnRows(ret.seed)
      if(page===3)o.field='phase'
      if(page===5&&o.view==='local')o.view='axis'
      build()
    }catch(e){
      loading=null;console.error(e)
      if(version===generation){root.innerHTML='<div class="panel hgStatus">Portal study unavailable. <button>Retry</button></div>';root.querySelector('button').onclick=()=>open(frame,view)}
    }
  }
  new ResizeObserver(draw).observe(root)
  return {open,visible,close,pause}
}
