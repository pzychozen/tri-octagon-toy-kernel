import {diagram,history,fmt,pct,mint,gold,blue,pink,hues} from './seed-plots.js'
import * as rhythm from './rhythm.js'
import {rhythmPlot,pickStart} from './rhythm-plots.js'
import * as planar from './planar.js'
import {planarPlot} from './planar-plots.js'
import * as portal from './portal.js'
import {portalPlot} from './portal-plots.js'
const $=key=>document.getElementById('sd'+key)
const views=['fingerprint','memory','grid','axis','tower']
const names=['Fingerprint','Seed memory','Operator laboratory','Half-turn','Golden tower']
const buttons=['Read fingerprint','Run exchange','Run both modes','Replay 100 steps','Run 600 passes']
const hints=[
 'The orange dots are 120° apart. Their mean isolates the third harmonic.',
 'Colors show origins at nearby screen positions. White ticks show group means. The view rescales each pass.',
 'Mint is positive and amber is negative. Each panel uses its own maximum magnitude.',
 'Look along the balanced axis. The white ring marks the exact half-turn of the input.',
 'The spectrum uses the final window. Line heights show the square root of relative amplitude.'
]
const methods=[
 ['Rotate every angle by 0°, 120° and 240°. Average the three readings of sin θ + 0.37 cos 3θ. Repeat with a −30° offset. Divide both results by 0.37 to get the real and imaginary parts of H₃.',
 'January uses the three planar velocity headings. Gravity is valid through #772. The four classes are the nearest axes of H₃. Ties within 10⁻¹² remain unresolved. The shape error matches all three targets one-to-one.',
 'The helicity examples start at corridor 0, positive helicity, flip on. Compare the incoming and outgoing angles of the November TGMO stage. The first transfer has undefined input phases and is skipped. Observatory reads the current saved phases.'],
 ['Each preparation contains 40 glyphs in each of three origins. We keep 10 per frequency band per origin. Original sites reproduce the March geometry. Centered groups only translate it. Shuffled sites permute positions within each band, keeping each glyph’s amplitude and drive.',
 'For the first K passes the selected fraction of each external neighbor weight is active. Unused weight stays with the receiver. A blocked control reads exactly the same position history, graph and drive with no direct external exchange. Shared band centers can still transmit positional influence.',
 'Transfer measures the mean absolute net contribution of outside neighbors before the sine and H gain. The foreign fraction transports origin weights through the averaging step only. It omits forcing, clipping and position feedback.',
 'For each origin and band, five glyphs calibrate the nearest mean and five are held out. The classifier sees amplitude alone. Current means update each pass. Frozen means stay at their initial values. Equal guesses average 33.3%. The three group ranks use all known origin labels, including the held-out members. They describe group contrast separately from the accuracy test.',
 'Origin by contact separates glyphs that received no outside links, then splits recipients by foreign tracer weight. The 50% split is exploratory. The blocked readout uses the same test glyphs as each active group. Small groups can give unstable percentages.',
 'The sweep contains 12 fixed preparations, shuffle seed 38 and the default drive. The March timing comparison replays the two-parent study in notebook 038. Neither reference plot changes with the experiment controls.',
 'The placement study repeats each of the 12 preparations with shuffle seeds 38–43. To break the link between amplitude and origin, the scrambled control permutes starting amplitudes within each band and calibration or test split. Positions can diverge after joining. Each plotted point averages six repeats.'],
 ['January REFU adds the periodic lattice term and tanh injection to the same incoming field, multiplies by the scheduled gain and applies RPCO. The injection is per update. Paper mode sends zero to one and inverts negative magnitudes. Signed mode preserves sign and zero.',
 'RMS uses adjacent updates. Floor and cap rates count log inputs outside the limits. The diffusion check Δt(a⁻² + b⁻²) ≤ 0.5 is sufficient for pure 2D diffusion only. Each panel retains selected snapshots. The CSV includes every pass.',
 'The three-site preset repeats a column across the second axis. Its stencil is the same matrix D/a² as the three-channel graph. Open Half-turn to follow the complex triad.'],
 ['The balanced axis is (1,1,1)/√3. For each real and imaginary channel triple, the common component is fixed by the graph while the transverse component scales by 1−3g. At g = 2/3 the transverse plane rotates by π. The triangles show the dual tetrahedra projected along this same axis, with the three channels identified with x, y and z for comparison.',
 'Research 032 uses g = 0.6668, ε = 0.0002, λ = 0.001 and 2,000 samples. Each timeline point compares an actual step to isolated predictions from the same incoming state. The graph g control changes only the graph comparator.',
 'The restart panel uses 100 fresh updates starting at the chosen recorded sample. All variants share that state. Change is half the sum of absolute differences in normalized channel intensities. A phase kick preserves instantaneous intensities but can change later interference.',
 'In the 400-seed reference study, 121 ended below velocity 0.8. From #1899 their median one-step change was 80.1% in the full model, 78.9% for the isolated half-turn and 0.045% with the graph removed. Each run contributes its own median.'],
 ['This is the March Tower II branch, with five nearest neighbors, band-wide fusion, signed RPCO and a scheduled sine drive. Frequency labels are assigned at initialization. The tower does not learn new labels. Survival tests mean |R| above 0.01 per band.',
 'The observed spectrum uses the selected final window with mean or linear trend removed. Dashed markers show the assigned frequencies folded into 0 to 0.5 cycles per pass. The peak is a Fourier bin, which may reflect drift or imposed modulation.',
 'L is recomputed from incoming mean |R|. Changed counts compare actual compression with a fixed L on the same preclip input. They do not rerun the subsequent dynamics. Try the drive-off and low-bound controls.']
]
const options=items=>items.map(([v,s])=>'<option value="'+v+'">'+s+'</option>').join('')
const select=(key,label,items)=>'<label>'+label+'<select name="'+key+'">'+options(items)+'</select></label>'
const field=(key,label,v,min,max,step='any')=>'<label>'+label+'<input required type="number" name="'+key+'" value="'+v+'" min="'+min+'" max="'+max+'" step="'+step+'"></label>'
const pair=(...s)=>'<div class="fields">'+s.join('')+'</div>'
const note=s=>'<small>'+s+'</small>'
const btn=(key,s)=>'<button type="button" data-sd="'+key+'">'+s+'</button>'
const head=s=>'<h3>'+s+'</h3>'
const block=(title,s)=>'<section>'+head(title)+s+'</section>'
const row=(s,v)=>'<div class="row">'+s+'<b>'+v+'</b></div>'
const large=s=>'<strong>'+s+'</strong>'
const avg=a=>a.reduce((s,t)=>s+t,0)/a.length
const count=v=>v.toLocaleString('en-US')
const gseed=v=>field('seed','Seed',v,0,999999,1)
const sine=()=>field('sine','Sine drive',.01,0,.03)
const breath=()=>field('breathing','Breathing ε',1,0,10)
const presets={
 fingerprint:()=>select('channel','Measured angles',[['gravity','January · gravity'],['free','January · free'],['live','Observatory · Ω'],['positive','TGMO · positive row'],['negative','TGMO · negative row']])+
   head('Jump to reset')+btn('402','402  ·  Three targets')+btn('770','770  ·  Last reset')+head('Projection')+note('Read the fingerprint at three rotations, then turn the measurement by −30° and repeat.')+note('The original angles stay fixed.'),
 memory:()=>select('case','Seed family',Array.from({length:12},(_,i)=>[i,[42,73,104].map(s=>s+i*100).join(' · ')]))+
   select('layout','Placement',[['shuffle','Shuffle within bands'],['original','Original sites'],['center','Align group centers']])+
   pair(field('gate','Open passes',30,0,300,1),field('exchange','Weight',1,0,1),field('shuffle','Shuffle seed',38,0,999999,1),sine(),breath())+
   head('Matched tests')+btn('march','Original merger')+btn('thirty','30 passes of exchange')+btn('all','Continuous exchange')+btn('block','No direct exchange')+note('Every run includes a blocked control on the same graph.'),
 grid:()=>btn('axis','Half-turn · Research 032 ↗')+
   select('start','Field',[['noise','Gaussian noise'],['triad','Three sites · −½, 0, 2'],['wave','Periodic wave'],['flat','Uniform 0.5']])+
   pair(select('n','Sites per axis',[64,32,128,3].map(x=>[x,x])),gseed(0),field('steps','Steps',100,1,400,1),field('dt','Time step',.05,0,1),
   field('a','Scale a',1,.2,4),field('b','Scale b',.6,.2,4),field('k','Injection κ',.1,0,2),field('scale','Tanh scale',1,.1,10),field('lam','Gain λ',.5,0,5),field('L','Clip L',10,.25,20),field('eps','Offset ε',1e-6,1e-12,.1),select('constant','Probe c',[['unit','1'],['phi','φ'],['pi','π'],['tau','τ'],['e','e'],['sqrt2','√2'],['ln2','ln 2']]))+
   btn('three','Three-site stencil')+btn('uniform','Uniformity control'),
 axis:()=>btn('grid','← January operator grid')+btn('toHarmonics','Harmonics ↗')+pair(field('seed','SIMS seed',24,0,399,1),field('anchor','Restart at',1899,0,1899,1))+
   field('g','Graph comparator g',.6668,.6,.6675)+note('Actual replay stays at g = 0.6668. The comparator changes independently.')+btn('half','Exact ⅔ comparator')+btn('cross','Last velocity ≥ 0.8')+btn('end','Final update · #1999')+head('Two comparisons')+note('The timeline predicts one update from each recorded input. Restarts follow 100 consecutive updates.'),
 tower:()=>pair(gseed(2038),field('bands','Bands',4,2,8,1),field('width','Width',2,.5,8),field('eta','Mixing η',.001,0,.003),sine(),field('lam','Gain λ',.05,0,.5),field('base','Base L',9,.5,10),breath())+
   head('Final spectrum')+pair(field('window','Passes',350,50,550,1),select('trend','Remove',[['mean','Mean'],['linear','Linear']]))+
   btn('quiet','Disable sine drive')+btn('fixed','Hold L fixed')+btn('low','Test a lower bound')+note('80 glyphs · 600 passes. Compare the same seed across settings.')
}
const panels={
 fingerprint:['Rotation sweep','H₃ compass'],
 memory:['Sites & amplitude','Held-out predictions','Exchange weights','Study · 12 preparations','March · drive timing','Study · six placements','Origin by contact'],
 grid:['Linear field','First preclip & sign','Log magnitude'],
 axis:['Real projection','100-step restarts','Imaginary projection'],
 tower:['Bound L','Mean resonance']
}
function save(file,text,type){
 const link=document.createElement('a')
 link.href=URL.createObjectURL(new Blob([text],{type}));link.download='srg-'+file;link.click()
 setTimeout(()=>URL.revokeObjectURL(link.href),5000)
}
function csv(file,keys,rows){
 save(file+'.csv',[keys,...rows].map(d=>d.join(',')).join('\r\n')+'\r\n','text/csv')
}
const rad=Math.PI/180
function byContact(frame,train){
 const groups=Array.from({length:3},()=>[0,0,0])
 for(const [k,r] of [frame.r,frame.blocked].entries()){
   const means=[0,1,2].map(j=>avg(r.slice(j*40,j*40+40).filter((_,i)=>train[i+j*40])))
   r.forEach((v,i)=>{
     if(train[i])return
     const row=groups[!frame.received[i]?0:frame.foreign[i]<.5?1:2]
     if(!k)row[0]++
     const d=means.map(m=>Math.abs(v-m))
     if(d.indexOf(Math.min(...d))===Math.floor(i/40))row[k+1]++
   })
 }
 return groups
}
export function readAngles(a){
 const f=t=>avg(a.map(x=>Math.sin(x+t)+.37*Math.cos(3*(x+t))))
 const trio=t=>avg([0,120,240].map(d=>f(t+d*rad)))/.37
 const x=trio(0),y=trio(-30*rad)
 const margin=Math.abs(Math.abs(x)-Math.abs(y))
 const axis=[x,y,-x,-y],cls=margin<=1e-12?-1:axis.indexOf(Math.max(...axis))
 return [x,y,Math.hypot(x,y),cls,margin,f(0),Math.hypot(x-avg(a.map(t=>Math.cos(3*t))),y-avg(a.map(t=>Math.sin(3*t))))]
}
function fingerprint(src,channel){
 const srg=['positive','negative'].includes(channel),archive=['free','gravity'].includes(channel)
 const angles=[],compare=[]
 const rows=src.map((v,j)=>{
   const a=srg?v[1]:v
   const q=Math.min(j+1,770)%4
   const target=archive?[0,1,2].map(k=>(30*q+120*k)*rad):srg?v[0]:null
   angles.push(a);compare.push(target)
   const [x,y,m,cl,margin,raw,err]=readAngles(a)
   const bad=target?Math.min(...[0,1,2].flatMap(offset=>[-1,1].map(s=>Math.max(...a.map((v,k)=>{
     const d=v-target[(offset+s*k+3)%3];return Math.abs(Math.atan2(Math.sin(d),Math.cos(d)))/rad
   }))))):null
   const u=srg?readAngles(v[0]):null
   return [j+(archive?1:srg?2:0),x,y,m,cl,margin,raw,err,bad,...a,...(u?[u[0],u[1]]:[null,null])]
 })
 return {columns:'sample real imaginary magnitude class margin raw error shape_deg angle_A angle_B angle_C pre_real pre_imag'.split(' '),rows,angles,compare}
}
const traces={
 fingerprint:{'Third harmonic':[[3,'|H₃|'],[5,'Margin']],Components:[[1,'Real'],[2,'Imaginary']],'Raw fingerprint':[[6,'F(0)']]},
 memory:{'Origin accuracy':[[5,'Current'],[7,'Blocked'],[6,'Frozen'],[19,'Chance']],'Group means':[[1,'A'],[2,'B'],[3,'C']],'Centered means':[[20,'A'],[21,'B'],[22,'C']],'Outside weight':[[11,'Direct'],[14,'Foreign']],'Exchange effect':[[12,'Transfer'],[15,'Response']],'Group diversity':[[4,'CV']],'Cross edges':[[9,'Choices']]},
 grid:{'Field spread':[[4,'Paper'],[12,'Signed']],'RMS step':[[5,'Paper'],[13,'Signed']],'Floor rate':[[6,'Paper'],[14,'Signed']],'Cap rate':[[7,'Paper'],[15,'Signed']],Fingerprint:[[8,'Paper'],[16,'Signed']],'Gain applied':[[2,'Factor']]},
 axis:{'24 updates':[[6,'A'],[7,'B'],[8,'C']],'All channel shares':[[6,'A'],[7,'B'],[8,'C']],'Prediction error':[[16,'Graph'],[17,'Half-turn']],'Velocity & center':[[1,'Speed'],[2,'Center']]},
 tower:{'Bound history':[[2,'L']],'Mean resonance':[[3,'|R|']],'Clip hits':[[4,'Floor'],[5,'Cap'],[6,'Changed']],'Active bands':[[7,'Alive']]}
}
const buttonsByMode={fingerprint:'Rotation readings',memory:'Glyph values',axis:'Restart results',grid:'Field snapshot',tower:'Spectrum'}
views.push(...rhythm.rhythmViews)
names.push(...rhythm.titles)
buttons.push(...rhythm.actions)
methods.push(...rhythm.guides)
const rhythmUI=rhythm.rhythmUI({select,field,pair,head,btn,note,row,block,large})
Object.assign(presets,rhythmUI.presets)
Object.assign(panels,rhythm.displays)
Object.assign(traces,rhythm.metrics)
views.push(...planar.views)
names.push(...planar.titles)
buttons.push(...planar.actions)
methods.push(...planar.guides)
const planarUI=planar.ui({select,field,pair,head,btn,note,row,block,large})
Object.assign(presets,planarUI.presets)
Object.assign(panels,planar.panels)
Object.assign(traces,planar.traces)
views.push(...portal.views)
names.push(...portal.titles)
buttons.push(...portal.actions)
methods.push(...portal.guides)
const portalUI=portal.ui({select,field,pair,head,btn,note,row,block,large})
Object.assign(presets,portalUI.presets)
Object.assign(panels,portal.panels)
Object.assign(traces,portal.traces)
export function instruments({api,notice,index}){
 const root=document.getElementById('seedLab')
 let view='fingerprint',data,pos=0,run,id,cfg,timer,gen=0,controls,loadedId,frame=0,windowStart=0
 const visible=()=>!root.hidden&&!document.getElementById('observations').hidden
 const mode=()=>+$('View').value
 const pause=()=>{clearInterval(timer);timer=null;$('Play').textContent='▶'}
 const input=key=>$('Form').elements.namedItem(key)
 const isRhythm=(which=view)=>rhythm.rhythmViews.includes(which)
 const isPlanar=(which=view)=>planar.views.includes(which)
 const isPortal=(which=view)=>portal.views.includes(which)
 const group=(which=view)=>isPortal(which)?'portal':isPlanar(which)?'planar':isRhythm(which)?'rhythm':'seed'
 let pick=null
 const focus=i=>{if(!data)return;pos=Math.min(data.rows.length-1,Math.max(0,i));render()}
 function meta(){
   const source=document.getElementById('obsSource')
   source.textContent=({fingerprint:'Third harmonic',memory:'120 glyphs · 3 origins',grid:'January · periodic grid',axis:'SIMS · ε 0.0002',tower:'Tower II · 80 glyphs',harmonics:'Angular markers',attractors:'RTM · +Bx²',averaging:'Scalar clock · π'})[view]
   if(isPlanar())source.textContent=view==='saturation'?'Scalar reference':'041 · 2,400 runs'
   if(isPortal())source.textContent='042 · Historical pair'
   for(const k of ['seed','rhythm','planar','portal'])document.getElementById(k+'Mode').classList.toggle('on',group()===k)
   source.title='Read-only SRG observation'
 }
 function configure(next,values,jump,initialPanel=0){
   pause();view=next;meta()
   const k=views.indexOf(view)
   $('Title').textContent=names[k];$('Run').textContent=buttons[k]
   for(const el of $('Tabs').children){
     el.hidden=group(el.dataset.seed)!==group()
     el.classList.toggle('on',el.dataset.seed===(view==='axis'?'grid':['clock-test','reset-test'].includes(view)?'after-link':view))
   }
   $('Inputs').innerHTML=presets[view]()
   if(view==='after-link')input('reading').value=1
   if(view==='reset-test')input('branch').value=1
   if(view==='carrier-study')input('mask').value=2
   if(view==='stability')input('slice').value=2
   $('Inputs').scrollTop=$('Results').scrollTop=0
   pick=null
   $('Image').classList.toggle('pick',view==='attractors'||isPlanar()||isPortal())
   for(const [k,v] of Object.entries(values||{}))if(input(k))input(k).value=v
   if(view==='fingerprint')input('channel').options[2].disabled=!run
   if(view==='harmonics')input('source').options[1].disabled=!run
   load(jump,initialPanel)
 }
 async function load(jump,initialPanel=0){
   if(view==='harmonics'){
     const live=input('source').value==='live'
     input('seed').disabled=live
     $('Inputs').querySelector('[data-sd=toAxis]').disabled=live
   }
   if(view==='matching')input('other').disabled=input('compare').value==='time'
   if(view==='saturation'){
     input('gain').disabled=input('law').value==='cos'
     input('deg').disabled=!input('gain').disabled
   }
   document.getElementById('pgJump').hidden=!isPortal()
   if(isPortal())portal.sync(input)
   if(!$('Form').reportValidity())return
   const keep=(isRhythm()||isPlanar()||isPortal())&&cfg?.view===view&&data
   const panel=keep?mode():initialPanel,metric=keep?$('Metric').value:null
   const stamp=++gen
   portal.cancel()
   pause();data=null
   root.setAttribute('aria-busy','true')
   $('Busy').hidden=false;$('Busy').textContent='Computing '+names[views.indexOf(view)]+'…'
   $('Results').innerHTML='';$('Tag').textContent='…'
   for(const el of ['CSV','More','Config','Play'])$(el).disabled=true
   const p={view}
   for(const [key,v] of new FormData($('Form')))p[key]=Number.isFinite(+v)?+v:v
   try{
     let result
     if(isPortal()){
       result=await portal.compute(p)
       if(stamp!==gen||!result)return
       jump??=keep&&p.slice===cfg.slice&&p.start===cfg.start?pos:portal.start(p,result)
     }else if(isPlanar()){
       result=await planar.compute(p,api)
       if(stamp!==gen)return
       jump??=view==='saturation'?200:keep?pos:23
     }else if(isRhythm()){
       result=await rhythm.compute(p,api,run,id)
       if(stamp!==gen)return
       jump??=view==='harmonics'?(p.source==='live'?index():result.rows.length-1):view==='attractors'?Math.min(7,p.steps):result.cutIndex
     }else if(view==='fingerprint'){
       let src
       if(p.channel==='live'){
         const s=run.series
         src=[]
         for(let i=0;i<s.t.length;i++){
           const a=[s.arg0[i],s.arg1[i],s.arg2[i]]
           if(!a.every(Number.isFinite)||![s.mag0[i],s.mag1[i],s.mag2[i]].every(v=>v>0))break
           src.push(a)
         }
         if(!src.length)throw Error('No valid nonzero phase triad. Choose another input.')
         p.run=id
       }else src=(await api('api/seeds',p)).angles
       if(stamp!==gen)return
       result=fingerprint(src,p.channel)
     }else{
       result=await api('api/seeds',p)
       if(stamp!==gen)return
       if(view==='memory'){
         if(!controls)controls=await api('api/seeds',{view:'controls'})
         if(stamp!==gen)return
         result.controls=controls
         const means=[1,2,3].map(k=>avg(result.rows.map(r=>r[k])))
         result.rows.forEach(r=>r.push(1/3,...means.map((m,k)=>r[k+1]-m)))
         result.columns.push('chance','A_centered','B_centered','C_centered')
       }
     }
     cfg=p;loadedId=id;data=result
     const items=panels[view].slice()
     if(view==='tower'){
       result.assigned.forEach((f,i)=>items.push('Band '+(i-Math.floor(p.bands/2))+' · '+fmt(f,3)))
       traces.tower['Band amplitudes']=result.assigned.map((f,i)=>[8+i,String(i-Math.floor(p.bands/2))])
     }
     $('View').innerHTML=options(items.map((v,i)=>[i,v]))
     const metrics=Object.keys(traces[view]).filter(k=>k!=='Relative length'||['real','imag'].includes(p.component))
     $('Metric').innerHTML=options(metrics.map(v=>[v,v]))
     if(view==='reset-test')$('Metric').value='One reset'
     $('View').value=panel
     if(metrics.includes(metric))$('Metric').value=metric
     $('Step').min=data.rows[0][0];$('Step').max=data.rows.at(-1)[0]
     $('Slider').max=data.rows.length-1
     $('Mode').className='';$('Mode').textContent='Read-only · saved state unchanged'
     root.setAttribute('aria-busy','false');$('Busy').hidden=true
     for(const el of ['CSV','More','Config','Play'])$(el).disabled=false
     focus(jump??({fingerprint:p.channel==='gravity'?769:0,memory:p.gate,grid:view==='grid'?data.frames.find(f=>f.at>=Math.min(5,p.steps)).at:0,axis:1998,tower:599})[view])
   }catch(e){
     if(stamp!==gen)return
     data=null;$('Busy').hidden=false;$('Busy').textContent=e.message;root.setAttribute('aria-busy','false');notice(e.message)
     for(const el of ['CSV','More','Config','Play'])$(el).disabled=true
   }
 }

 function render(){
   if(!data||!visible())return
   const r=data.rows[pos],v=mode(),k=views.indexOf(view)
   $('Slider').value=pos;$('Step').value=r[0];$('Tag').textContent='#'+r[0]
   let out='',hint=hints[k],caption='',extra=buttonsByMode[view]
   if(view==='fingerprint'){
     const helicity=r[12]!=null
     caption=({gravity:'Gravity · seed 1234',free:'Free · seed 1234',live:'Observatory · Ω',positive:'TGMO · positive',negative:'TGMO · negative'})[cfg.channel]+'  /  #'+r[0]
     out=block('Third harmonic',large(fmt(r[3],5))+row('Class',r[4]<0?'Unresolved':r[4])+row('Margin',fmt(r[5]))+row('Real',fmt(r[1]))+row('Imaginary',fmt(r[2])))+
       block('Three-turn mean',row('0°',fmt(.37*r[1],6))+row('−30°',fmt(.37*r[2],6))+row('Recovery error',fmt(r[7],3))+
       note('Compared with direct averaging of the tripled phases.'))
     if(helicity){
       const rot=Math.atan2(r[2]*r[12]-r[1]*r[13],r[1]*r[12]+r[2]*r[13])/rad
       out+=block('TGMO stage',row('H₃ rotation',r[3]>1e-12?fmt(rot,2)+'°':'—')+row('Expected',(cfg.channel==='positive'?'+':'−')+'96.48°')+note('Amber shows the input to TGMO. Mint shows the output.'))
     }else if(r[8]!=null)out+=block('Triangle',row('Command',Math.min(770,r[0])%4)+row('Shape error',fmt(r[8],2)+'°')+note(r[0]>770?'No further reset. Graded against step 770.':'Best permutation of three received headings against the command.'))
     else out+=block('Input',note('Recorded Ω phases through the first undefined heading.'))
   }
   if(view==='memory'){
     const n=cfg.gate
     const rank=values=>{
       const order=[0,1,2].sort((a,b)=>values[b]-values[a])
       return order.map((j,k)=>(!k?'':values[j]===values[order[k-1]]?' = ':' > ')+'ABC'[j]).join('')
     }
     const blocked=data.frames[pos].blocked
     const bMean=[0,1,2].map(j=>avg(blocked.slice(j*40,j*40+40)))
     caption='Seeds '+[0,31,62].map(k=>k+data.seed).join(' / ')+'  ·  '+(pos===0?'At join':pos<=n&&cfg.exchange?'Gate open':'Gate closed')
     out=block('Held-out accuracy',large(pct(r[5]))+row('Blocked',pct(r[7]))+row('Frozen means',pct(r[6]))+row('Chance','33.3%')+note('60 test glyphs · amplitude only'))+
       block('Group order',row('At join',rank(data.rows[0].slice(1,4)))+row('Now',rank(r.slice(1,4)))+row('Blocked',rank(bMean)))+
       block('Direct exchange',row('Cross links',count(r[9])+' / '+(pos?600:0))+row('Active to date',count(r[18]))+row('Reached',data.frames[pos].received.filter(n=>n>0).length+' / 120')+row('Net transfer',fmt(r[12],5))+row('Foreign fraction',pct(r[14]))+row('Vs blocked · MAE',fmt(r[15],5))+
       note(r[13]?'Exchange measured through pass '+Math.min(n,pos)+'.':'No direct exchange measured yet.'))+
       block('Resonance',row('Group spread',pct(r[4]))+['A','B','C'].map((s,j)=>row(s,fmt(r[j+1],5))).join('')+row('Clip hits to date',r[17]))
     if(v===1)hint='Rows are true origins. Columns are predictions. Each row contains 20 unseen glyphs.'
     if(v===2)hint='Direct mixing weight averaged per receiver. Closed gates give zero weight even when neighbors cross.'
     if(v===6){
       const f=data.frames[pos]
       f.contact=byContact(f,data.train)
       hint='Held-out glyphs grouped by incoming links and foreign tracer weight. The 50% split is exploratory.'
       const sum=key=>controls.placements.reduce((s,r)=>s+Number(r[key]),0)
       const low=sum('received_test')-sum('majority_test'),high=sum('majority_test')
       out=block('Study · pass 300',row('Below 50% outside',pct((sum('received_correct')-sum('majority_correct'))/low))+row('At least 50%',pct(sum('majority_correct')/high))+note('Pooled recipients across 72 placements. The chart follows your current pass.'))+out
     }else if(v===5){
       extra='Placement study'
       hint='One point per preparation, averaged over six placements at pass 300. Dashed line marks chance.'
       caption='Reference · continuous exchange'
       const mean=key=>pct(avg(controls.placements.map(r=>+r[key])))
       out=block('72 placements',row('Exchange',mean('final'))+row('Frozen means',mean('frozen'))+row('Blocked',mean('blocked'))+row('Scrambled',mean('scrambled'))+note('Scrambling breaks the initial link between origin and resonance within bands.'))+head('Current run ↓')+out
     }else if(v>=3){
       extra=v===3?'12-case study':'March timing'
       hint=v===3?'Reference sweep · mean held-out accuracy after 300 passes. The dashed line marks chance.':'Reference replay · final mean |R| versus the parents’ bound difference.'
       caption='Reference study · fixed settings'
       const separate=controls.separate.map(d=>+d.separate)
       out=block('Reference · '+(v===3?'12 families':'10 timings'),v===3?row('Continuous','37.9%')+row('Blocked','52.6%')+note('Default site shuffle. All 12 families exchanged resonance.'):row('Original r','−0.857')+row('Sine aligned r','+0.839')+note('The phase of the imposed drive changes the association.')+row('Separate r',fmt(Math.min(...separate),3)+'–'+fmt(Math.max(...separate),3))+note('Six separate pairs shared only the clock and drive schedule.'))+head('Current run ↓')+out
     }
   }
   if(view==='grid'){
     frame=data.frames.reduce((a,f,j)=>f.at<=pos?j:a,0)
     caption=data.n+' × '+data.n+'   ·   '+(v===1?'Input to RPCO · step 1':'Field snapshot #'+data.frames[frame].at)
     out=block('Pass '+pos,large(fmt(r[2])+' ×')+row('Diffusion index',fmt(data.diffusion,3))+note(data.diffusion<=.5?'Within the pure diffusion bound.':'Above 0.5. Pure diffusion may amplify contrast.'))+
       [3,11].map((j,m)=>block(m?'Signed mode':'Paper mode',row('Mean',fmt(r[j]))+row('Spread',fmt(r[j+1]))+row('Floor / cap',pct(r[j+3])+' / '+pct(r[j+4]))+row('Probe',fmt(r[j+5])))).join('')
     if(v===1)hint='The first two modes see the same input. Negative sites invert in paper mode and retain their sign in signed mode.'
   }
   if(view==='axis'){
     caption='Seed '+cfg.seed+'  ·  '+(v===1?'Restart #'+cfg.anchor:'Step '+(r[0]-1)+' → '+r[0])
     out=block('Transverse factor',large(fmt(1-3*cfg.g,6))+row('Graph error',fmt(r[16],6))+row('Exact ⅔ error',fmt(r[17],6))+row('Kick error',fmt(r[18],2)))+
       block('Recorded step',row('Velocity',fmt(r[1]))+row('Center before',pct(r[2]))+row('Share change',pct(r[15]))+row('Channel A in',pct(r[3]))+row('Channel A out',pct(r[6])))+
       block('100-step restart',row('Full · 1 step',pct(data.variants.full.one))+row('Full · 2 steps',pct(data.variants.full.two))+row('No graph · 1',pct(data.variants.no_graph.one))+note('Median change from #'+cfg.anchor+'. The timeline follows the full replay.'))
     if(v===1){hint='Same starting state in each branch. Distances compare normalized intensities, from zero to one.'}
   }
   if(view==='tower'){
     const a=data.spectra[v],peak=Math.max(...a),j=a.indexOf(peak)
     caption='FFT · final '+cfg.window+' passes'
     out=block('Peak · cycles / pass',large(peak>1e-14?fmt(data.bins[j],5):'Flat')+row('Bin width',fmt(1/cfg.window,5))+row('Amplitude',fmt(peak,5)))+
       block('Pass '+r[0],row('Incoming mean',fmt(r[1]))+row('Bound L',fmt(r[2]))+row('Floor / cap',r[4]+' / '+r[5])+row('Changed vs fixed',r[6])+row('Above 0.01',r[7]+' / '+cfg.bands))+
       block('Drive · mean |R|',data.assigned.map((f,j)=>row(fmt(f,5),fmt(r[8+j]))).join('')+note('The trace cursor changes the readings. The final spectrum stays fixed.'))
   }
   if(isRhythm())({out,hint,caption,extra}=rhythmUI.render(view,data,pos,v,cfg))
   if(isPlanar())({out,hint,caption,extra}=planarUI.render(view,data,pos,v,cfg))
   if(isPortal())({out,hint,caption,extra}=portalUI.render(view,data,pos,v,cfg))
   $('Results').innerHTML=out;$('Caption').textContent=caption;$('Hint').textContent=hint
   $('More').textContent=extra+' ↓'
   const metric=$('Metric').value
   const series=traces[view][metric].map(([j,name],index)=>[j,name,hues[index]]).filter(([j])=>!(view==='after-link'&&data.replay&&j===13))
   $('Legend').innerHTML=series.map(([,s,c])=>'<span><i style="background:'+c+'"></i>'+s+'</span>').join('')
   windowStart=metric==='24 updates'?Math.max(0,Math.min(pos-12,data.rows.length-24)):0
   const rows=metric==='24 updates'?data.rows.slice(windowStart,windowStart+24):data.rows
   if(isPortal())pick=portalPlot($('Image'),view,data,pos,v,cfg)
   else if(isPlanar())pick=planarPlot($('Image'),view,data,pos,v,cfg)
   else if(isRhythm())rhythmPlot($('Image'),view,data,pos,v)
   else diagram($('Image'),view,data,view==='grid'?frame:pos,v)
   history($('Chart'),rows,series,pos-windowStart,view==='memory'?cfg.gate:null)
 }
 $('Form').onsubmit=e=>{e.preventDefault();load()}
 $('Inputs').oninput=()=>{$('Mode').textContent='Edited · run to apply';$('Mode').className='pending'}
 $('Inputs').onchange=e=>{
   if(isPortal()&&e.target.tagName==='SELECT'){
     if(e.target.name==='branch')$('View').value=1
     if(e.target.name==='suite'){
       const cut=e.target.value==='cut'
       input('amount').value=cut ? .025 : .05
       input('reading').value=cut?1:2
     }
     return load()
   }
   if(isPlanar()&&e.target.tagName==='SELECT'){
     if(e.target.name==='axis')$('View').value=1
     if(e.target.name==='precision')$('View').value=3
     return load()
   }
   if(e.target.name==='channel'||e.target.name==='source')load()
   if(e.target.name==='component')load(pos)
 }
 $('Inputs').onclick=e=>{
   const key=e.target.dataset.sd
   if(!key)return
   pause()
   if(isPortal()){
     if(portal.presetsByKey[key]){
       for(const [k,val] of Object.entries(portal.presetsByKey[key]))input(k).value=val
       return load(({original:32,signflip:2,short:256,common:256})[key])
     }
     if(!data)return
     if(key==='clockStudy')return configure('clock-test')
     if(key==='resetStudy')return configure('reset-test')
     if(key==='carrierStudy'||key==='swapStudy'){
       const {write,amount,grid}=cfg
       const fromStudy=['carrier-study','channel-swap'].includes(view)
       return configure(key==='carrierStudy'?'carrier-study':'channel-swap',
         {write,amount,...(fromStudy?{grid,floor:cfg.floor}:{})},fromStudy?pos:23)
     }
     if(/^peak[012]$/.test(key))return focus(data.timing[+key.at(-1)].t)
     if(key==='carrierPeak'){
       const best=Math.max(...data.rows.map(a=>a[5]))
       return best>0?focus(data.rows.findIndex(a=>a[5]===best)):notice('The memory trace stays at zero.')
     }
     if(key==='returnMemory')return configure('after-link')
     if(key==='aligned'){
       for(let j=1;j<=16;j++)if(data.rows[(j+pos)%16][4])return focus((j+pos)%16)
     }
     if(key==='firstFull'||key==='lastFull')return data.full.length?focus(key==='firstFull'?data.full[0]:data.full.at(-1)):notice('No lag has 96 correct signs at this threshold.')
     if(key==='retain')return configure('after-link',{amount:cfg.change==='turn'&&Math.abs(cfg.amount)>=.0001&&Math.abs(cfg.amount)<=.09?Math.abs(cfg.amount):.025})
     if(key==='replayCell'){
       const {alpha,tk,mk,damping}=data.cells[pos]
       return configure('portal',{alpha,tk,mk,damping,steps:3000},2999,1)
     }
     if(key==='escape'||key==='fallback'){
       if(key==='escape'&&cfg.slice!==2){input('slice').value=2;return load(0)}
       if(key==='fallback'&&cfg.slice===0){input('slice').value=1;return load(0)}
       for(let n=1;n<=35;n++){
         const i=(pos+n)%35,c=data.cells[i]
         if(key==='escape'?c.regime==='ESCAPE':c.fallback)return focus(i)
       }
       return notice('No matching cell in this slice.')
     }
     if(key==='response'){
       const j=[data.first,data.firstShell].filter(i=>i>=0)
       return j.length?focus(Math.min(...j)):notice('No response above the threshold.')
     }
     return focus(({early:1,late:data.rows.length-1,cut:0,lag:256})[key]??pos)
   }
   if(isPlanar()){
     if(key.startsWith('goto')&&data)return move(key.slice(4))
     if(key==='s24'||key==='s5')return focus(key==='s24'?23:4)
     if(key==='exception'&&data){
       const a=data.pair.error
       for(let j=1;j<=a.length;j++){
         const ix=(pos+j)%a.length
         if(Math.abs(a[ix])>1e-12){$('View').value=1;return focus(ix)}
       }
       return notice('All valid pairs agree within tolerance.')
     }
     if(key==='hit'&&data)return data.hit<0?notice('No threshold hit in this span.'):focus(data.hit)
     if(planar.settings[key]){
       for(const [k,v] of Object.entries(planar.settings[key]))input(k).value=v
       if(key==='flagged')$('View').value=3
       if(key==='repeat')$('View').value=3
       if(key==='mixed'||key==='orthogonal')$('View').value=0
       return load(key==='flagged'?25:undefined)
     }
     return
   }
   if(key==='grid'||key==='axis'){configure(key);return}
   if(key==='toHarmonics')return data&&configure('harmonics',{seed:cfg.seed,component:mode()===2?'imag':'real'},pos+1)
   if(key==='toAxis'){
     if(data&&cfg.source==='sims')configure('axis',{seed:cfg.seed},Math.max(0,pos-1),cfg.component==='imag'?2:0)
     return
   }
   if(['stop','turn','terminal'].includes(key)){
     if(!data)return
     if(key==='turn'){
       const next=data.full.find(c=>c[3]>pos)
       if(!next)return notice('No further complete circuit before divergence.')
       return focus(next[3])
     }
     return focus(key==='stop'?data.cutIndex:data.rows.length-1)
   }
   if(key==='swap'){
     if(input('x0').reportValidity()){input('x0').value=1/+input('x0').value;load(pos)}
     return
   }
   if(rhythm.values[key]){
     for(const [k,v] of Object.entries(rhythm.values[key]))input(k).value=v
     return load(view==='harmonics'?pos:undefined)
   }
   if(key==='402'||key==='770'){
     if(cfg?.channel!=='gravity'||!data){input('channel').value='gravity';load(+key-1)}
     else focus(+key-1)
     return
   }
   if(key==='cross'||key==='end'){
     if(!data)return
     const j=key==='cross'?data.rows.findLastIndex(r=>r[1]>=.8):data.rows.length-1
     if(j<0){notice('Velocity never reached 0.8 in this replay.');return}
     $('View').value=0;focus(j);return
   }
   const vals={march:{layout:'original',gate:300,exchange:1,case:0,sine:.01,breathing:1},
     thirty:{layout:'shuffle',gate:30,exchange:1},all:{layout:'shuffle',gate:300,exchange:1},
     block:{layout:'shuffle',gate:0},three:{start:'triad',n:3,k:0,lam:0,dt:.05,a:1,b:1},
     uniform:{start:'flat',k:0,lam:0},quiet:{sine:0},fixed:{breathing:0},low:{base:1,breathing:1},
     half:{g:2/3}}[key]
   if(vals){for(const [k,v] of Object.entries(vals))input(k).value=v;load(key==='three'?1:undefined)}
 }
 $('Reset').onclick=()=>configure(view)
 function move(next){
   if(['channel-swap','carrier-study'].includes(view)&&['channel-swap','carrier-study'].includes(next)&&data&&view!==next){
     const {grid,amount,write,floor}=cfg
     return configure(next,{grid,amount,write,floor},pos)
   }
   if(isPlanar(next)&&isPlanar()&&data&&view!=='saturation'&&view!==next)
     return configure(next,{deg:cfg.deg,alpha:cfg.alpha},next==='saturation'?undefined:pos)
   configure(next)
 }
 for(const b of $('Tabs').children)b.onclick=()=>move(b.dataset.seed)
 $('View').onchange=$('Metric').onchange=render
 $('Slider').oninput=()=>{pause();focus(+$('Slider').value)}
 $('Step').onchange=()=>{pause();if(data)focus(Math.round(+$('Step').value)-data.rows[0][0])}
 $('Prev').onclick=()=>{pause();focus(pos-1)}
 $('Next').onclick=()=>{pause();focus(pos+1)}
 $('Image').onpointerdown=e=>{
   if(!data||e.button!==0)return
   const rect=$('Image').getBoundingClientRect()
   if(isPortal()){
     pause()
     const j=pick?.(e.clientX-rect.left,e.clientY-rect.top)
     if(j?.mask!=null){input('mask').value=j.mask;return load(pos)}
     if(j!=null)focus(j)
     return
   }
   if(isPlanar()){
     pause()
     const hit=pick?.(e.clientX-rect.left,e.clientY-rect.top)
     if(hit?.cell){
       input('alpha').value=hit.cell.a;input('deg').value=hit.cell.deg;return load(pos)
     }
     if(hit?.index!=null)focus(hit.index)
     return
   }
   if(view!=='attractors')return
   input('x0').value=pickStart(e.clientX-rect.left,rect.width,data)
   load(0)
 }
 $('Chart').onpointerdown=e=>{
   if(!data)return
   pause()
   const rect=$('Chart').getBoundingClientRect(),n=$('Metric').value==='24 updates'?Math.min(24,data.rows.length):data.rows.length
   focus(windowStart+Math.round(Math.max(0,Math.min(1,(e.clientX-rect.left-57)/(rect.width-78)))*(n-1)))
 }
 $('Play').onclick=()=>{
   if(timer){pause();return}
   if(!data)return
   if(pos===data.rows.length-1)focus(0)
   $('Play').textContent='Ⅱ'
   const stride=view==='averaging'?Math.ceil(data.rows.length/400):1
   timer=setInterval(()=>{if(pos>=data.rows.length-1||!visible())pause();else focus(pos+stride)},80)
 }
 $('CSV').onclick=()=>csv(view,data.columns,data.rows)
 $('Config').onclick=()=>save(view+'.json',JSON.stringify({...cfg,sample:data.rows[pos][0],panel:$('View').selectedOptions[0].text,metric:$('Metric').value},null,2),'application/json')
 $('More').onclick=()=>{
   const file=view+'-'+data.rows[pos][0]
   if(isPortal()){
     const d=portal.details(data,pos)
     return csv(file,d.columns,d.rows)
   }
   if(isRhythm()||isPlanar())return csv(file,data.detail.columns,data.detail.rows)
   if(view==='memory'){
     if(mode()>=3&&mode()<=5){
       const arr=mode()===3?controls.experiment:mode()===5?controls.placements:controls.merger
       return csv(file,Object.keys(arr[0]),arr.map(o=>Object.values(o)))
     }
     const f=data.frames[pos]
     return csv(file,['id','origin','band','calibration','x','y','z','R','blocked','incoming_links','sum_outside_weight','foreign_fraction'],f.r.map((v,j)=>[j,'ABC'[Math.floor(j/40)],data.bands[j],data.train[j],...f.x[j],v,f.blocked[j],f.received[j],f.exposure[j],f.foreign[j]]))
   }
   if(view==='axis')return csv(file,['variant','median_one','median_two','final_error','update','A','B','C'],Object.entries(data.variants).flatMap(([name,d])=>d.shares.map((v,j)=>[name,d.one,d.two,d.error,cfg.anchor+j,...v])))
   if(view==='tower')return csv(file,['cycles_per_pass','L','mean',...data.assigned.map(v=>'drive_'+v)],data.bins.map((v,j)=>[v,...data.spectra.map(s=>s[j])]))
   if(view==='grid'){
     const f=data.frames[frame]
     return csv(file,['step','theta','phi','first_preclip','paper','signed'],data.first.map((v,j)=>[f.at,Math.floor(j/data.n),j%data.n,v,f.fields[0][j],f.fields[1][j]]))
   }
   const a=data.angles[pos]
   csv(file,['degrees','fingerprint','three_way_mean'],Array.from({length:361},(_,j)=>{
     const d=readAngles(a.map(t=>t+j*rad));return [j,d[6],.37*d[0]]
   }))
 }
 $('Help').onclick=()=>{
   const k=views.indexOf(view)
   $('MethodName').textContent=names[k];$('Text').innerHTML=methods[k].map(s=>'<p>'+s+'</p>').join('')
   $('Dialog').showModal()
 }
 $('Done').onclick=()=>$('Dialog').close()
 new ResizeObserver(render).observe($('Image').parentNode)
 return {views,pause,group,open(rid,record,next,link){
   id=rid;run=record
   if(views.includes(next)||!data||loadedId!==rid)configure(views.includes(next)?next:view,link)
   else{meta();render()}
 }}
}
