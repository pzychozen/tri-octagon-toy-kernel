import {geometry,flags,arc,ratio,phaseFor,eased,rad} from './cube-math.js'
import {gate,grid,handoff,intervals,mod,lower,upper,triple,tripleAngle,gateCoefficients,pose,panelArcs} from './inner-gate.js'
import {wrap,array,rings,archive,trajectory,pairedSweep,coverage,outlines,spinProfiles,turnPair} from './harmonic-math.js'
import {plots,seekChart,teal,blue,gold,muted,pink} from './harmonic-plots.js'
import {trial} from './gate-trial.js'

export const instruments={'cube-gate':'Inner gate','cube-modes':'Cube modes',rings:'Rotating rings',
  'ring-sampling':'Height & sampling',corridors:'Corridors','gate-trial':'Transfer test'}
const $=id=>document.getElementById('hg'+id)
const num=(x,n=4)=>x==null?'—':Math.abs(x)<1e-12?(0).toFixed(n):Math.abs(x)<.0001?x.toExponential(2):x.toFixed(n)
const deg=(x,n=2)=>x==null?'—':num(x,n)+'°'
const pct=(v,n=2)=>num(v*100,n)+'%'
const show=(name,txt)=>'<div class="row"><span>'+name+'</span><b>'+txt+'</b></div>'
const title=t=>'<h3>'+t+'</h3>',note=t=>'<p>'+t+'</p>'
const big=(t,c=teal)=>'<div class="reading" style="color:'+c+'">'+t+'</div>'
const color=(t,c)=>'<span style="color:'+c+'">'+t+'</span>'
const group=txt=>'<div class="hgGroup">'+txt+'</div>'
const button=(k,t,v='')=>'<button data-hg="'+k+'" data-v="'+v+'">'+t+'</button>'
const options=(o,v)=>Object.entries(o).map(([k,t])=>'<option value="'+k+'" '+(k==v?'selected':'')+'>'+t+'</option>').join('')
const choose=(key,label,o,v)=>'<label>'+label+'<select data-set="'+key+'">'+options(o,v)+'</select></label>'
const list=values=>Object.fromEntries(values.map(x=>[x,x]))
const table=(head,rows)=>'<table><thead><tr>'+head.map(x=>'<th>'+x+'</th>').join('')+'</tr></thead><tbody>'+
  rows.map(r=>'<tr>'+r.map(x=>'<td>'+x+'</td>').join('')+'</tr>').join('')+'</tbody></table>'
const scaleKeys=[.78,.84,.97],angles=[28,28.5,30,31.5,32]
const orders=[3,4,6,12],shapes={radial:'Radial control',rotor:'Rigid pattern',mixed:'Rigid + fixed fourfold'}
const signals={peak:'Peak gap / width',open:'Binary opening',count:'Active arc count',contact:'Signed A / B',size:'Relative size',flag:'Selected flag'}
function defaults(){
  return {s:.84,theta:30,shell:0,share:0,motion:'fixed',speed:15,direction:1,ease:false,panel:0,lens:'Lens',focus:true,n:144,
    az:44,tilt:52,zoom:1.26,order:4,pattern:'rotor',method:'analytic',z:0,radius:1,relative:false,density:1,height:.75,res:104,
    lambda:0,seed:24,tick:200,source:'position',scope:'Archive',signal:'open',flag:2,frame:'lab',
    rule:2,decay:.98,noise:.15,pulse:true,trialSeed:42}
}
function controls(S){
  const select=(k,t,o)=>choose(k,t,o,S[k])
  const range=(key,label,min,max,step)=>'<label>'+label+'<output id="hg'+key+'">'+S[key]+'</output>'+
    '<input type="range" data-slide="'+key+'" min="'+min+'" max="'+max+'" step="'+step+'" value="'+S[key]+'"></label>'
  const check=(k,label)=>'<label class="hgCheck"><input type="checkbox" data-check="'+k+'" '+(S[k]?'checked':'')+'>'+label+'</label>'
  const scale=range('s','Inner scale',.50,.99,.0001)+group(scaleKeys.map(s=>button('s',s,s)).join(''))+
    group(button('s','First touch',lower)+button('s','Last closure',upper))+
    (S.page==='cube-gate'?group(button('onset','Triple onset')+button('triple','3 arcs · 0.99')):'')
  const rotate=select('order','Input order m',list(orders))+select('pattern','Reference signal',shapes)
  const sampler=(S.page==='rings'?select('method','Sample rule',{analytic:'Direct',nearest:'Nearest cell',linear:'Bilinear'}):'')+
    select('density','Cells per reference unit',list([1,2,4,8,16]))+
    range('radius','Ring radius multiplier',.5,1.5,.05)+range('z','Plane offset',0,8,.25)
  const playback=select('motion','Rotation',{fixed:'Still shells',twist:'Counter-turn',together:'Turn together'})+
    select('speed','Mean speed',{1:'1° / s',5:'5° / s',15:'15° / s',30:'30° / s',60:'60° / s'})+
    check('ease','Ease at 30° handoffs')
  const panel=select('panel','Outer panel',{0:'Panel 0',1:'Panel 1',2:'Panel 2'})
  if(S.page==='cube-gate')return scale+panel+select('lens','Inspection',{'Lens':'Panel & lens','3D':'3D contact','Grid':'Point samples'})+
    check('focus','Zoom near transfer')+title('Sampling')+select('n','Points per turn',list([72,144,360,720,1440]))+
    playback+select('share','Resize',{0:'Cubes only',0.5:'Both layers',1:'Shells only'})+
    note('Pink marks the part of an inner arc outside the outer panel. A gold point is a tangency. Drag the 3D view to orbit.')
  if(S.page==='cube-modes')return scale+panel+select('frame','Spatial frame',{lab:'Laboratory',moving:'Co-rotating'})+
    select('signal','Spin measurement',signals)+select('flag','Flag for identity trace',Object.fromEntries(flags.map(f=>[f.id,f.id+' · '+f.v+' → '+f.end])))+
    playback+note('The top view measures shape around the axis. The plot measures change during a turn. A and B have opposite signs. An edge tie gives zero.')
  if(S.page==='rings')return rotate+sampler+select('speed','Turn rate',{1:'1° / s',5:'5° / s',15:'15° / s',30:'30° / s',60:'60° / s'})+
    note('The fixed component stays in the laboratory frame. The moving readout multiplies each coefficient by exp(+imθ). Phase is blank below 10⁻¹⁰.')
  if(S.page==='ring-sampling')return select('height','Archived height',list(array(17,i=>+(.6+.05*i).toFixed(2))))+
    check('relative','Divide by mean ring gain')+title('Independent control')+sampler+
    note('The reference field is radial. The true fourth harmonic vanishes. Ring radii start at 6, 8, 10, 12 and 14 units. Refining the grid keeps them and the offset fixed.')+
    note('The table contains measurements from the archive. This control does not rerun the Laplace solver.')
  if(S.page==='corridors')return select('height','Pyramid height',list([.75,.9]))+select('res','Grid n',list([84,92,104,116,128]))+
    range('seed','Seed',0,399,1)+group(button('seed','Seed 24',24)+button('seed','Next block',S.seed<200?200:0))+
    select('source','Freeze targets from',{position:'Position run',heading:'Heading run'})+
    select('lambda','Pairwise coupling λg',list(S.lambdas))+
    select('scope','Curve source',{Archive:'Archive · 400 seeds',Seed:'Replay · selected seed'})+
    note('Both arrows use the same trajectory. The empirical curves average separate runs. Targets were inferred from the zero-coupling rows and held fixed across this replay.')+
    note('Closely passing bodies can amplify numerical differences. Per-body streaks retain time order.')
  return scale+select('rule','Example link',{0:'Disconnected',1:'Always',2:'Geometry gate',3:'Shift by 30°'})+
    check('pulse','Send only within ±3° of transfer')+range('decay','Receiver retention',0,1,.01)+range('noise','Noise amplitude',0,1,.05)+
    range('trialSeed','Trial seed',1,300,1)+button('batch','New trials')+note('An isolated receiver follows y′ = ρy + link × input + noise. The imposed link is optional and never writes to either shell or to TORMENT.')
}
function gateSummary(S,D){
  const p=D.g.panels[S.panel],I=D.window
  const touched=p.tangent.length
  const single=p.active.map(id=>p.arcs[id].circle+' #'+id).join(' · ')
  const timing=S.ease?I.easedCoverage:I.coverage
  const rows=[...new Set([...D.ids,...p.active,...p.tangent])]
  return title('Inner arcs → outer panel '+S.panel)+big(p.count?single:touched?'Tangency':'Closed',p.count?pink:touched?gold:teal)+
    show('Active arcs · cuts',p.count+' · '+p.roots)+show('Tangencies',touched)+
    (touched?show('Tangent flags',p.tangent.join(' · ')):'')+
    show('Peak / width',num(p.peak,8))+show('Inner wire / width',num(D.g.wireGap,6))+
    show('Cube radius / width',num(D.g.inner.r,6))+
    table(['Circle','Flag','Gap / width'],rows.map((id,i)=>{const q=p.arcs[id];return [color(q.circle,[teal,blue,gold][i]||gold),id,num(q.gap,7)]}))+
    title('Across a full turn')+show('Regime',I.state)+show('Open angle',pct(I.coverage,4))+
    show('Uniform · eased',pct(I.coverage)+' · '+pct(I.easedCoverage))+
    show('Time open / 60°',S.motion==='together'?'Relative turn held':num(60*timing/S.speed,4)+' s')+
    (S.s>=triple?show('Three arcs · angle',pct(I.weights[3],4)):'')+
    show('Shell rotation',deg(S.shell,2))+
    (I.entry!=null&&I.entry>0?show('Opening',num(I.entry,5)+'–'+deg(60-I.entry,5)):'')+
    (S.s<upper&&I.segments.find(a=>a.count===2&&a.to===30)?.from>0?show('Both near 30°',num(I.segments.find(a=>a.count===2&&a.to===30).from,5)+'–'+deg(60-I.segments.find(a=>a.count===2&&a.to===30).from,5)):'')+
    title(S.n+' points per turn')+
    table(['Offset','0','1','2','3','Mean'],D.grids.map(g=>[deg(g.offset,3),...g.histogram,num(g.mean,4)]))+
    show('Open samples',D.grids.map(g=>pct(g.open)).join(' · '))+
    title('Active flags by panel')+D.g.panels.map(p=>show('Panel '+p.panel,p.active.join(' · ')||'—')).join('')+
    note('Counts refer to distinct arcs. Exports include the cuts, tangencies and both ordered sampling grids. A crossing alone conveys no signal.')
}
function modeSummary(S,D){
  const q=D.g.panels[S.panel],a=D.spins
  return title('Relative turn')+big(q.count?q.active.map(x=>'#'+x).join(' · '):q.tangent.length?'Tangency':'Closed')+
    show('Size · tetrahedron',pct(D.G.gain)+' · '+(D.contact||'edge'))+
    show('Signed gap',num(q.peak,7))+title('Spatial amplitude · ψ')+
    table(['m','Shell','Square','Diag.'],orders.map((m,i)=>[m,...D.outlines.map(o=>num(o.modes[i][S.frame].mag,4))]))+
    title('Spatial phase · '+(S.frame==='lab'?'fixed':'moving'))+
    table(['m','Shell','Square','Diag.'],orders.map((m,i)=>[m,...D.outlines.map(o=>deg(o.modes[i][S.frame].phase,1))]))+
    title('Spin amplitude · θ')+table(['Signal','m3','m6','m12'],D.profiles.map((p,i)=>[['Gap','Open','Count','A / B','Size','Flag'][i],...[0,2,3].map(j=>num(p.modes[j].mag,3))]))+
    title('Exact binary coefficients')+show('G₆',num(a.m6,7))+show('G₁₂',num(a.m12,7))+
    show('|G₁₂ / G₆|',Math.abs(a.m6)<1e-12?'—':num(Math.abs(a.m12/a.m6),5))+
    note('Spin amplitudes use 3,600 uniform angle samples. Six narrow openings can produce a strong order 12 without any square.')
}
function ringSummary(S,D){
  const m=D.ring.modes[S.order-1],ref=D.reference.modes[S.order-1]
  return title('Order '+S.order+' · complex readout')+big(num(m.lab.mag,6))+
    show('Relative magnitude',num(m.relative,6))+show('Lab phase',deg(m.lab.phase))+
    show('Moving phase',deg(m.moving.phase))+show('Lab shift from 0°',m.lab.phase==null||ref.lab.phase==null?'—':deg(wrap(m.lab.phase-ref.lab.phase)))+
    title('Modes on five rings')+table(['m','Magnitude','Lab','Moving'],D.ring.modes.map((a,i)=>[i+1,num(a.lab.mag,4),deg(a.lab.phase,1),deg(a.moving.phase,1)]))+
    title('Archived 45° turn')+show('Smallest Δ phase','0.055°')+show('Largest Δ phase','2.352°')+
    note('The archived pyramid values are for order 4. A rigid 45° turn reverses that coefficient. A fixed component changes the comparison.')
}
function samplingSummary(S,D){
  const [a,b]=D.heightRows
  const values=D.methods.map(r=>r[D.densities.indexOf(S.density)])
  return title('Pyramid at h = '+S.height)+big(a.modes[3].mag===null?'Missing':'Fourth harmonic')+
    table(['Measure','0°','45°'],[['A₄',...D.heightRows.map(r=>num(r.A4))],['R₄',...D.heightRows.map(r=>num(r.modes[3].mag))],
      ['R₄ / mean',...D.heightRows.map(r=>r.gain?num(r.modes[3].mag/r.gain):'—')],['Phase',...D.heightRows.map(r=>deg(r.modes[3].phase,2))],
      ['D₄',...D.heightRows.map(r=>r.gain?num(r.modes[3].mag/Math.max(...[1,5,7].map(i=>r.modes[i].mag)),3):'—')]])+
    show('Phase change',a.gain?deg(wrap(b.modes[3].phase-a.modes[3].phase),4):'—')+
    show('|Half-sum| · |Half-difference|',num(D.pair?.common.mag,3)+' · '+num(D.pair?.contrast.mag,3))+
    show('Box R₄','Missing')+note('All 17 box values are missing. The archive cannot locate a crossover.')+
    title('Radial control · order 4')+['Direct','Nearest','Bilinear'].map((k,i)=>show(k,num(values[i][S.relative?'relative':'mag'],7))).join('')+
    note('The mean of the five ring means is the denominator for the relative display. This control tests the sampler on a smooth field with no angular signal.')
}
function corridorSummary(S,D){
  const a=D.archive,q=D.path
  return title('Archive · integrated lock')+big('Δ '+num(a.diff,6))+
    table(['Source','Position','Heading'],[['400 seeds',num(a.position.mean),num(a.heading.mean)],['Seed '+S.seed,num(a.position.auc[S.seed]),num(a.heading.auc[S.seed])],['Replay',...D.sweep.auc.map(x=>num(x))]])+
    show('Mean absolute gap',num(a.absolute,6))+show('Same targets',a.matched?'All blocks':'No · see export')+
    title('Frozen target angles')+note(q.targets.map(x=>deg(x)).join('   '))+show('Circle covered',pct(coverage(q.targets)))+
    title('Replay · λg = '+S.lambda)+table(['Lock','Position','Heading'],[['All',...q.lock.map(x=>pct(x,1))],...q.hits.map((r,i)=>['Body '+(i+1),...r.map(x=>pct(x/800,1))])])+
    show('Longest streaks','Position / heading')+q.longest.map((r,i)=>show('Body '+(i+1),r.join(' / '))).join('')+
    note('The target source is the '+S.source+' block, seeds '+D.source.first+'–'+(D.source.first+199)+'. The replay recomputes both angles after each velocity and position update.')
}
function trialSummary(S,D){
  const t=D.trial
  return title('Isolated experiment')+big('64 paired trials')+note('Random initial angles, paired noise and opposite messages. All links stop after sample 720. The shaded region is disconnected.')+
    title('Sign accuracy from y')+table(['Link','During','+60','Duty'],t.test.map(q=>[q.rule,...[q.during,q.after,q.opens].map(v=>pct(v,1))]))+
    title('Post-cut separation')+t.test.map(q=>show(q.rule,num(q.gap,5))).join('')+
    note('During uses the sign of the mean receiver value over the turn. +60 uses only the receiver value 60 steps after cutoff. Ties score half.')+
    note('The input is added by design. Persistence follows the chosen retention factor. The matching shift preserves gate duty and changes its timing.')
}

function gatePlot(F,S,ids,window,center,focus){
  const h=focus?3:30
  const xs=array(361,i=>center-h+2*h*i/360)
  const gaps=xs.map(t=>panelArcs(F,pose(F,S.s,t),S.panel))
  const series=ids.map((id,i)=>({color:i?blue:teal,y:gaps.map(row=>1000*row[id].gap)}))
  if(S.s>upper)series.push({color:gold,y:gaps.map(row=>1000*Math.max(...row.filter(a=>!ids.includes(a.id)).map(a=>a.gap)))})
  series.push({color:pink,dash:[3,5],y:gaps.map(row=>1000*Math.max(...row.map(a=>a.gap)))})
  const shade=window.segments.filter(v=>v.count).map(v=>[Math.max(xs[0],center-30+v.from),Math.min(xs.at(-1),center-30+v.to),v.count===3?'#c4a6ff38':v.count===2?'#ff799a19':'#63ecd21a']).filter(v=>v[0]<v[1])
  return {xs,series,shade}
}
function headings(S,D){
  const key=(a,c)=>color(a,c)
  switch(S.page){
    case 'cube-gate':{
      const p=D.g.panels[S.panel],a=D.ids.map((id,i)=>key(p.arcs[id].circle+' · '+id,i?blue:teal))
      return ['Inner lens → outer panel '+S.panel,a.join('   /   '),'Signed gap × 1,000',(S.s>upper?key('Other arcs',gold)+' / ':'')+key('Peak across 24 arcs',pink)]
    }
    case 'cube-modes':return ['Axial outlines','Normalized support · ψ',signals[S.signal],key('One relative turn · θ',blue)]
    case 'rings':return ['Reference rings · order '+S.order,key('Laboratory',blue)+' / '+key('Moving',gold),'Pooled ring gain','Azimuth ψ']
    case 'ring-sampling':return ['Pyramid R₄'+(S.relative?' / mean':''),key('0°',teal)+' · '+key('45°',gold)+'   /   height h','Radial control',key('Direct',teal)+' · '+key('Nearest',gold)+' · '+key('Bilinear',blue)+'   /   density']
    case 'corridors':return ['Same three bodies',key('Position',blue)+' · '+key('Heading',gold),'Lock fraction · '+(S.scope==='Archive'?'400 seeds':'seed '+S.seed),'Pairwise coupling λg']
    default:return ['Receiver y · '+D.trial.test[S.rule].rule,key('Positive',teal)+' · '+key('Negative',gold),'Input schedule',key('Link',blue)+' · '+key('Pulse',gold)+'   /   step']
  }
}
const summary={'cube-gate':gateSummary,'cube-modes':modeSummary,rings:ringSummary,'ring-sampling':samplingSummary,corridors:corridorSummary,'gate-trial':trialSummary}
function transport(S){
  if(['ring-sampling','gate-trial'].includes(S.page))return ''
  const td=S.page==='corridors'
  const stops=td?[1,100,200,400,600,800]:S.page==='rings'?[0,15,30,45,60,90,180,360]:[0,...angles,60,90,120]
  return '<div class="hgTransport"><div class="hgGroup">'+button('play','▶ Play')+button('reverse',S.direction===1?'↺':'↻')+
    '<input id="hgSeek" aria-label="'+(td?'Trajectory sample':'Relative angle')+'" type="range" min="'+(td?1:0)+'" max="'+(td?800:360)+'" step="'+(td?1:.001)+'">'+
    '<output id="hgRead"></output></div>'+group(stops.map(x=>button('stop',x+(td?'':'°'),x)).join(''))+'</div>'
}
export function harmonicWorkspace(root,navigate){
  let F,S=defaults(),D={},raf=0,last=0,phase=0,meshData=null,request,previous,version=0,drag
  const memo=new Map()
  function cached(name,key,make){
    const k=JSON.stringify(key)
    if(memo.get(name)?.key!==k)memo.set(name,{key:k,value:make()})
    return memo.get(name).value
  }
  function pause(){
    cancelAnimationFrame(raf);raf=last=0
    const button=root.querySelector('[data-hg=play]')
    if(button)button.textContent='▶ Play'
  }
  function close(){pause();version++;root.classList.remove('hgWorkspace')}
  function prepare(){
    const {theta,s,panel}=S
    if(S.page==='cube-gate'){
      const g=gate(F,s,theta),ids=handoff(F,panel,theta)
      const window=cached('window',s,()=>intervals(s))
      const center=Math.min(5,Math.floor(theta/60))*60+30,focus=S.focus&&Math.abs(theta-center)<=3
      const chart=cached('chart',[s,panel,center,focus],()=>gatePlot(F,S,ids,window,center,focus))
      const grids=cached('grid',[s,S.n,S.direction],()=>[0,180/S.n].map(a=>grid(F,s,S.n,a,S.direction)))
      return {g,ids,window,chart,grids}
    }
    if(S.page==='cube-modes'){
      const G=geometry(F,'contact',s,theta,S.share),g=gate(F,s,theta)
      const contact=Math.abs(mod(theta,60)-30)<1e-8?'':Math.cos(3*theta*rad)>0?'A':'B'
      const profiles=cached('profiles',[s,panel,S.flag],()=>spinProfiles(F,s,panel,S.flag))
      return {G,g,contact,profiles,outlines:outlines(F,theta,S.shell),spins:gateCoefficients(intervals(s).coverage)}
    }
    if(S.page==='rings'){
      const cfg={theta,contrast:S.pattern==='radial'?0:.35,fixed:S.pattern==='mixed'?.24:0,order:S.order,density:S.density,z:S.z,radius:S.radius,method:S.method}
      return {ring:rings(cfg),reference:cached('reference',{...cfg,theta:0},()=>rings({...cfg,theta:0}))}
    }
    if(S.page==='ring-sampling'){
      const heightRows=meshData.heights.filter(r=>r.shape==='pyramid'&&r.h===S.height)
      const xs=meshData.heights.filter(r=>r.shape==='box').map(r=>r.h)
      const series=[0,45].map((angle,i)=>({color:i?gold:teal,y:meshData.heights.filter(r=>r.shape==='pyramid'&&r.turn===angle)
        .map(r=>!r.gain?null:r.modes[3].mag/(S.relative?r.gain:1))}))
      const densities=[1,2,4,8,16]
      const methods=cached('sample',[S.z,S.radius],()=>['analytic','nearest','linear'].map(method=>densities.map(density=>{
        const m=rings({contrast:0,method,density,z:S.z,radius:S.radius}).modes[3]
        return {mag:m.lab.mag,relative:m.relative}
      })))
      return {heightRows,pair:turnPair(heightRows),xs,series,densities,methods,archive:meshData.heights}
    }
    if(S.page==='corridors'){
      const blocks=meshData.blocks.filter(b=>b.n===S.res&&b.height===S.height)
      const source=blocks.find(b=>b.mode===S.source&&b.first===Math.floor(S.seed/200)*200)
      const initial=meshData.starts[S.seed],lambdas=meshData.couplings
      const A=cached('archive',[S.height,S.res],()=>archive(meshData,S.height,S.res))
      const sweep=cached('sweep',[S.seed,source.targets],()=>pairedSweep(initial,source.targets,lambdas))
      const path=cached('path',[S.seed,source.targets,S.lambda],()=>trajectory(initial,source.targets,S.lambda))
      return {blocks,source,lambdas,initial,sweep,path,archive:A}
    }
    return {trial:cached('trial',[s,S.decay,S.noise,S.pulse,S.trialSeed],()=>trial(s,S.decay,S.noise,S.pulse,S.trialSeed))}
  }
  function draw(){
    if(!root.classList.contains('hgWorkspace')||!$('A')||root.hidden||root.closest('main').hidden)return
    D=prepare()
    plots($('A'),$('B'),F,S,D)
    const labels=headings(S,D)
    for(let i=0;i<4;i++)if($('H'+i).dataset.val!==labels[i]){
      $('H'+i).innerHTML=labels[i];$('H'+i).dataset.val=labels[i]
    }
    const text=summary[S.page](S,D)
    if(previous!==text){$('Stats').innerHTML=text;previous=text}
    if($('Seek')){
      $('Seek').value=S.page==='corridors'?S.tick:S.theta
      $('Read').textContent=S.page==='corridors'?'#'+S.tick:deg(S.theta,3)
    }
    if($('s'))$('s').textContent=num(S.s,6)
    if($('seed')){
      const b=root.querySelector('[data-hg=seed]:last-child')
      b.dataset.v=S.seed<200?200:0;b.textContent=S.seed<200?'Block 2':'Block 1'
    }
    const scaleButtons=root.querySelectorAll('[data-hg=s]')
    for(const b of scaleButtons)b.classList.toggle('picked',S.s===+b.dataset.v)
  }
  function advance(t){
    if(root.hidden||root.closest('main').hidden||document.hidden)return pause()
    const dt=last?Math.min((t-last)*.001,.075):0
    last=t
    if(S.page==='corridors'){
      phase+=dt*S.direction*60
      S.tick=1+Math.floor(mod(phase,800))
    }else if(S.page!=='rings'&&S.motion==='together'){
      S.shell=mod(S.shell+dt*S.direction*S.speed)
    }else{
      phase=mod(phase+dt*S.direction*S.speed)
      const next=S.ease&&S.page!=='rings'?eased(phase):phase
      if(S.motion==='twist'&&S.page!=='rings')S.shell=mod(S.shell-wrap(next-S.theta)/2)
      S.theta=next
    }
    draw();raf=requestAnimationFrame(advance)
  }
  function play(){
    if(raf)return pause()
    phase=S.page==='corridors'?S.tick-1:S.ease&&S.page!=='rings'?phaseFor(S.theta):S.theta
    root.querySelector('[data-hg=play]').textContent='Ⅱ Pause'
    raf=requestAnimationFrame(advance)
  }
  function jump(x){
    pause()
    if(S.page==='corridors')S.tick=x
    else{
      if(S.page!=='rings'&&S.motion==='twist')S.shell=mod(S.shell-(x-S.theta)/2)
      S.theta=x
    }
    draw()
  }
  function save(){
    pause()
    const payload={study:'043 × 044',settings:S,observer:instruments[S.page],data:D}
    if(S.page==='cube-gate'||S.page==='cube-modes'){
      payload.coordinates='Shell-local divided by outer width. All gaps are signed. Exact plane roots checked against every finite side.'
      payload.outerWidth=ratio(S.theta)**(-S.share)
      payload.panels=F.panels
      payload.vertices=flags.slice(0,8).map(f=>arc(D.g.inner,f,0))
      payload.vertexOrder='Ids 0 through 7'
    }
    if(S.page==='rings')payload.provenance='Analytic reference sampled on five rings. Azimuth and rotation use positive counterclockwise angles. No field solver.'
    if(S.page==='ring-sampling')payload.provenance='044 archive, sweep ending 100524. Nulls are missing measurements. Sampler tests use a separate radial reference.'
    if(S.page==='corridors')payload.provenance='Targets inferred from zero-coupling archive. Replay uses the same frozen targets for both samples. Independent historical blocks included.'
    if(S.page==='gate-trial')payload.provenance='Isolated prescribed receiver. Messages and link injected explicitly. No native exchange.'
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([JSON.stringify(payload)],{type:'application/json'}))
    a.download='044-'+S.page+'.json';a.click()
    setTimeout(()=>URL.revokeObjectURL(a.href),2000)
  }
  function syncScale(){
    const main=document.getElementById('scale')
    // The original slider only represents hundredths. Keep exact thresholds local.
    if(Math.abs(S.s*100-Math.round(S.s*100))<1e-9){
      main.value=S.s;main.dispatchEvent(new Event('input'))
    }
  }

  function build(){
    pause();previous=null
    const view=S.page
    root.innerHTML='<div class="cuTop"><div class="modes">'+button('return','← Cubes')+
      Object.entries(instruments).map(([k,t])=>'<button class="'+(view===k?'on':'')+'" data-hg="page" data-v="'+k+'">'+t+'</button>').join('')+
      button('bridge','Portal gate ↗')+'</div>'+button('export','Export JSON ↓')+'</div>'+
      '<section class="panel cuSide"><div class="subhead"><h2>'+instruments[view]+'</h2>'+button('reset','Reset')+'</div><div class="scroller">'+controls(S)+'</div></section>'+
      '<section class="hgMiddle">'+['A','B'].map((k,i)=>'<section class="panel hgPlot"><div class="bar"><b id="hgH'+2*i+'"></b><span id="hgH'+(2*i+1)+'"></span></div><div><canvas id="hg'+k+'" aria-label="'+instruments[view]+(i?' comparison':' measurement')+'"></canvas></div></section>').join('')+
      transport(S)+'</section>'+
      '<aside class="panel cuSide"><div class="subhead"><h2>Measurements</h2><small>043 × 044</small></div><div id="hgStats" class="scroller"></div></aside>'
    root.querySelectorAll('[data-hg]').forEach(b=>b.onclick=()=>{
      const v=b.dataset.v
      switch(b.dataset.hg){
        case 'page':return open(F,v)
        case 'return':return back(S)
        case 'bridge':return navigate('portal-gate')
        case 'stop':return jump(+v)
        case 'play':return play()
        case 'export':return save()
        case 'reverse':S.direction*=-1;b.textContent=S.direction===1?'↺':'↻';return draw()
        case 's':
          S.s=+v
          if(S.s===lower||S.s===upper){S.theta=S.s===lower?30:0;S.focus=S.s===lower}
          syncScale();break
        case 'onset':case 'triple':
          S.s=b.dataset.hg==='onset'?triple:.99
          S.theta=tripleAngle;S.lens='Lens';S.focus=false;syncScale();break
        case 'seed':S.seed=+v;break
        case 'batch':S.trialSeed=S.trialSeed%300+1;break
        case 'reset':S={...defaults(),page:view,lambdas:meshData?.couplings};syncScale();break
      }
      build()
    })
    root.querySelectorAll('[data-set]').forEach(el=>el.onchange=()=>{
      const k=el.dataset.set
      S[k]=typeof S[k]==='number'?+el.value:el.value
      draw()
    })
    root.querySelectorAll('[data-check]').forEach(el=>el.onchange=()=>{
      S[el.dataset.check]=el.checked
      if(el.dataset.check==='ease')phase=S.ease?phaseFor(S.theta):S.theta
      draw()
    })
    root.querySelectorAll('[data-slide]').forEach(el=>el.oninput=el.onchange=()=>{
      const k=el.dataset.slide
      S[k]=+el.value;$(k).textContent=el.value
      if(k==='s')syncScale()
      draw()
    })
    if($('Seek'))$('Seek').oninput=$('Seek').onchange=e=>jump(+e.target.value)
    function set(k,x){
      S[k]=x;root.querySelector('[data-set="'+k+'"]').value=x;draw()
    }
    function snap(e,xs){
      const x=seekChart(e,xs[0],xs.at(-1))
      return xs.reduce((a,b)=>Math.abs(x-a)<Math.abs(x-b)?a:b)
    }
    $('A').onpointerdown=e=>{
      if(view==='ring-sampling')set('height',snap(e,D.xs))
      if(view==='cube-gate'&&S.lens==='3D'){
        drag=[e.clientX,e.clientY,S.az,S.tilt]
        $('A').setPointerCapture(e.pointerId)
      }
    }
    $('A').onpointermove=e=>{
      if(!drag)return
      S.az=drag[2]+(e.clientX-drag[0])*.5;S.tilt=drag[3]+(e.clientY-drag[1])*.5;draw()
    }
    $('A').onpointerup=$('A').onpointercancel=()=>{drag=null}
    const seek=e=>{
      if(view==='corridors')set('lambda',snap(e,D.lambdas))
      else if(view==='ring-sampling')set('density',snap(e,D.densities))
      else if(view==='cube-gate')jump(Math.min(360,seekChart(e,D.chart.xs[0],D.chart.xs.at(-1))))
      else if(view!=='gate-trial')jump(seekChart(e,0,360))
    }
    $('B').onpointerdown=e=>{$('B').setPointerCapture(e.pointerId);seek(e)}
    $('B').onpointermove=e=>{if(e.buttons&&$('B').hasPointerCapture(e.pointerId))seek(e)}
    draw()
  }
  let back
  async function open(frame,view,source,returnTo){
    const generation=++version
    F=frame;drag=null;pause()
    if(returnTo)back=returnTo
    if(source){
      if(source.fit==='contact'){
        S.theta=source.theta;S.shell=source.shell;S.share=source.share;S.ease=source.ease;S.motion=source.motion
        S.direction=Math.sign(source.speed);S.speed=Math.abs(source.speed)
      }
      S.s=source.s
    }
    if(view==='corridors'&&S.height!==.75&&S.height!==.9)S.height=.75
    if(view==='ring-sampling'&&S.page==='corridors')S.height=.75
    if(view==='cube-gate'&&S.page!=='cube-gate')S.focus=Math.abs(mod(S.theta,60)-30)<=3
    S.page=view
    document.getElementById('obsSource').textContent='043 × 044 · Observers'
    root.classList.add('hgWorkspace')
    if((view==='corridors'||view==='ring-sampling')&&!meshData){
      root.innerHTML='<p class="panel hgStatus">Reading the archived tables…</p>'
      try{
        request??=fetch('/harmonics-data.json').then(r=>{if(!r.ok)throw Error('Archive unavailable');return r.json()})
        meshData=await request
        S.lambdas=meshData.couplings
      }catch{
        request=null
        if(generation===version){
          root.innerHTML='<div class="panel hgStatus">Unable to load the local 044 data. <button>Retry</button></div>'
          root.querySelector('button').onclick=()=>open(frame,view)
        }
        return
      }
    }
    if(generation===version)build()
  }
  new ResizeObserver(draw).observe(root)
  document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
  return {open,pause,close}
}
