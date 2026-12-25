import {routes,changes,defaults,axisLabels,carrierNames} from './portal-math.js'
export const views=['portal','stability','phase-probe','after-link','clock-test','reset-test','carrier-study','channel-swap']
export const titles=['Portal pair','Stability map','Phase probe','After disconnection','Clock alignment','Memory reset','Carrier study','Channel swap']
export const actions=['Run pair','Rebuild map','Apply change','Run memory test','Compare copies','Run reset test','Run carrier study','Compare orders']
export const panels={
 'carrier-study':['Carrier map','Memory range','Ratio at the cut'],
 'channel-swap':['Peak timing','Memory response','Signed product','Peak counts','Twin shift'],
 'clock-test':['Median error','Maximum error','Turn recovery'],
 'reset-test':['Correct directions','Signed differences','Median magnitude'],
 portal:['Twin dials','Shell motion','Signed product'],
 stability:['Regime','Center energy','Shell drift','Correlation check'],
 'phase-probe':['Phase & response','Input paths','Receiver traces'],
 'after-link':['Reference comparison','Signal decay','Direction by trial']
}
export const traces={
 'carrier-study':{'Signed memory':[[1,'Selected']],'Compare carriers':[[10,'Full'],[11,'Norm'],[12,'Ratios']],
   'Direction':[[2,'Same'],[3,'Opposite'],[4,'Unresolved']],'Log ratio':[[7,'Selected'],[9,'Full']],'Signed product':[[6,'ΔJ']],'Norm':[[8,'ΔN']]},
 'channel-swap':{'Signed memory':[[1,'Original'],[2,'Swapped'],[3,'Gap']],'Signed product':[[4,'Original'],[5,'Swapped']],
   'Log ratio':[[6,'Original'],[7,'Swapped']],'Gain':[[11,'Swapped / original']],'Raw twin shift':[[8,'ΔM']],
   'Above threshold':[[12,'Original'],[13,'Swapped'],[14,'Gap']],'Peak counts':[[15,'Original'],[16,'Swapped'],[17,'Gap']]},
 'clock-test':{'Reference error':[[5,'Median'],[6,'Maximum']],'Turn signs':[[9,'Correct'],[10,'Unresolved'],[11,'Wrong']]},
 'reset-test':{'Readability':[[1,'Intact'],[2,'Once'],[3,'Repeated'],[4,'Both']],'Magnitude':[[9,'Intact'],[10,'Once'],[11,'Repeated'],[12,'Both']],
   'One reset':[[14,'+ turn'],[18,'− turn']],'Repeated reset':[[15,'+ turn'],[19,'− turn']]},
 portal:{'Shell position':[[3,'A'],[4,'B']],'Signed product':[[1,'J A'],[2,'J B']],'Center':[[5,'Energy score']],
  'Cancellation':[[6,'T']],'Intrinsic':[[14,'A'],[15,'B']],'Memory':[[12,'A'],[13,'B']],'Gain':[[23,'A'],[24,'B']]},
 stability:{'Shell drift':[[16,'Max mean offset']],'Center':[[7,'Energy score']],'Throat occupancy':[[10,'Both near']],'Spread':[[9,'CV']]},
 'phase-probe':{'Receiver':[[1,'Δκ'],[2,'Δh'],[3,'Δ memory']],'Donor gate':[[9,'Δp A'],[10,'Δρ A']],
   'Phase':[[4,'Δ phase B']],'Signed product':[[5,'ΔJ B']],'Incoming':[[11,'Δρ'],[12,'Δp gain'],[13,'Δp spring']],'Shape':[[6,'Δ log ratio']]},
 'after-link':{'Direction':[[1,'Correct'],[2,'Unresolved'],[3,'Wrong']],'Identity':[[4,'Origin'],[5,'Both']],
   'Signed change':[[6,'+ turn'],[7,'− turn']],'Reference':[[12,'Frozen'],[13,'Free'],[14,'Twin']]}
}
const origin='Research 042 · The March 2026 portal uses two independent historical triads. These simulations run in this browser and leave the shared Observatory state untouched. Angles are in radians. Time is measured in updates.'
export const guides=[
 [origin,'The pair starts from (0.5+0.1i, 0.3−0.2i, 0.4+0.3i) and its conjugate. The standard run uses 500 independent updates before resetting the shells to half ln φ. Tick zero is the reset. The alternative (1, i, 1) skips burn-in to show both signs reversing together. All measurements in a frame use the same tick.',
 'Each dial shows the argument of the triad sum, its three individual oscillator phases and the separate 12-position counter. Both counters advance in the same direction. Shell height h controls proximity p = exp(−2(h − ln φ)²). Both links off sets α and the mutual spring to zero, retaining each local throat spring.',
 'J = Im(Ω₀ conj(Ω₁) Ω₂). Intrinsic chirality is the norm of Re Ω × Im Ω. Cancellation T = 1 − |J_A + J_B| / (|J_A| + |J_B| + 10⁻¹²). Even two zeros give T = 1. The center score (κ_A + κ_B) T p_A p_B does not measure a conserved flux. The center label bins a weighted norm with a shift for |J_center| above 0.05.'],
 [origin,'The three historical 7 × 5 slices share the same seven settings. The scanner runs each distinct tuple once and maps it to every matching cell. Choose a cell to replay it. The trace steps across throat strengths from left to right, starting with the smallest vertical parameter.',
 'Each 3,000-step run samples before the update. Classification uses ticks 2000–2999. Stable requires correlation below −0.95, both sign fractions above 95%, both shells within 0.3 of the target more than half the time, mean center score above 0.1 and coefficient of variation below 0.1. An escape can mean a bounded offset outside that band.',
 'An asterisk marks the original fallback −1 for standard deviation of J_A at most 10⁻¹². A ring marks a shared setting. The paired sign and occupancy counts are measured independently. Drift is the larger absolute offset of the two mean heights.'],
 [origin,'After 3,000 coupled updates, change A once at tick zero. B stays identical at the start. Compare with the unmodified pair. A rotation multiplies all components by exp(iδ). A rescaling multiplies by 1 + δ. The half-turn negates all components. The reflection −conj(Ω) preserves J exactly in the regular equations. Conjugation reverses J.',
 'The two inputs to B are A’s bounded norm ρ = κ / (1 + κ) and its proximity p. A’s J updates its memory, which drives its shell and changes p. This can transmit a phase-dependent change without B copying A’s phase. Input readings at tick n act on B at n + 1.',
 'For each path, replay the selected donor readings from the changed run and substitute the unturned readings for every other path. The proximity affects both gain and spring. First response is the first tick the oscillator distance or absolute shell change exceeds the detection floor. Input paths shows the next incoming differences.'],
 [origin,'The short experiment uses 3 donor angles × 4 receiver angles × 4 start times × 2 directions. The replay experiment uses 8 × 8 × 2. All cases use the same radial seed, independent phase offsets and 3,000 settled ticks. Turn A once. At lag zero, finish writing and remove both incoming terms or replace them with the same unturned donor tape. The receiver’s own throat spring remains.',
 'The frozen reference subtracts B’s memory before the turn. The free copy starts at disconnection from B’s saved pre-turn state and evolves for the elapsed lag alone. Its default age is four ticks before the turn, matching the period of the triple counter angle. The twin undergoes the same protocol with no turn. Free-copy scores apply only when both links are off.',
 'Memory M updates to 0.99 M + 0.01 J / (1 + |J|). Estimate the turn from the sign of its change versus the chosen reference. For norm, shell and log(|Ω₂| / |Ω₀|), use the opposite sign relative to the twin. The rule stays fixed even if a response reverses. Values at or below the absolute threshold are unresolved. Origin is the nearest prepared B phase to arg ΣΩ_B.',
 'Blocked uses unturned inputs during writing. Foreign substitutes the next donor with both tape signs for each assigned sign, doubling the cases. Origin and direction are scored separately. All trials are deterministic, with no added noise. These counts measure short-lived traces in prepared states. No universal lifetime or autonomous recall is inferred.']
]
const followup='Research 042 addendum · Each duration has 3 donor offsets × 4 receiver offsets × 4 start times. The same unturned twin serves both signs. Both cross terms end at the cut. B keeps its own spring. Lag zero is the cut itself.'
guides.push(
 [followup,'The 12-position counter advances 30° per tick. The triple-angle forcing advances 90°. A snapshot taken k ticks before a write of W ticks starts W + k ticks behind the receiver. Predict k by requiring (W + k) mod 4 = 0. This aligns the forcing phase. The rest of the state must also recur for the prediction to work.',
 'Rank all four snapshots by absolute memory error against the unturned twin before evaluating either sign. Values within 16 machine epsilons of the minimum share first place. Predicted wins count unique minima only. The 192 comparisons use 48 start conditions per duration. Each cell separately scores 96 turn directions using the sign of B minus the free copy, with the same absolute threshold.'],
 [followup,'At lag zero, record intact B. For the other branches replace the memory with the twin’s current value. In Repeated, repeat that replacement immediately before every free step. Measure immediately after the step. In Both, also restore all three complex oscillators once at the cut and leave the shell untouched.',
 'A single reset starts the memory difference at zero. Each free tick then carries 0.99 of that difference and adds 0.01 of the difference in J / (1 + |J|). The convolution check recomputes this sum from the oscillator history. The free shell cannot drive the oscillators once both links are off.',
 'Signed differences shows the median for each assigned sign, one branch at a time. Select shell position to compare the same controls with a negative sign rule. Only differences greater than the threshold count. Replacing memory with the twin’s value removes the message contrast in that variable. It does not erase the full machine.'])
const protocol='Both links are off from tick 0. One case consists of a preparation and an assigned sign. Each grid tests 3 donor offsets × 4 receiver offsets × 4 start times × 2 turns. The fresh grid changes both sets of offsets. The original study used 64 write ticks at ±0.025 rad. Changes to these controls are new experiments.'
guides.push(
 [protocol,'Reset memory, shell, velocity and counter to the no-turn twin. Keep selected oscillator factors from B. Read the carrier map by column for magnitudes and row for angles. Each cell reports median (B memory − twin memory) × assigned turn sign. Select a cell to inspect it. Signed values above the threshold count as same, below its negative as opposite. Anything in between is unresolved.',
 'The four factors are norm N (1), relative magnitudes rᵢ/N (2), common phase θ₀ (4) and phases θᵢ − θ₀ (8). Add their numbers for the export mask. Mask 10 replaces the common phase. Mask 14 retains it. The unit control sets both norms to one at the cut, keeping the relative magnitudes. Scale removal transplants a pure norm change and removes it again.',
 'The ratio display always reads the intact receiver at the cut. Use minus the sign of the change in ln(r₂/r₀) against the twin or the pre-turn value with a fixed 10⁻⁹ floor. Memory has a separate threshold. The lower 10⁻¹⁴ setting is exploratory. Opposite signs stay labelled as opposite. The range shows all signed memory differences and their median.'],
 [protocol,'Only the relative magnitudes survive (mask 2). In the second branch, exchange complex entries 0 and 2 once in B and in its own unturned twin. Keep the coefficients at 1, 1.08 and 1.24. This preserves J and norm at the cut and reverses the log ratio. Memory uses J at the next tick.',
 'Each order subtracts its own twin. Gap = swapped contrast − original contrast. The three signed traces are medians after multiplication by A’s original sign. Twin shift shows the raw difference between unturned controls. Gain is the median per-case swapped/original quotient for nonzero denominators. Thresholds affect counts only.',
 'Peak timing compares absolute values of the three median traces near their maxima. Each uses its own peak as 100%. The counts panel finds maxima separately for every trial, counting tied ticks at both locations. Unique counts exclude ties. A peak can occur below the readout threshold.',
 'Paired update accumulates ΔM from differences of bounded J before adding a common baseline. Direct subtraction compares the two stored memories and is sensitive to rounding. Both use the same browser oscillator states. A separate 50-digit replay of the study settings gave peaks at 21, 23 and 24 in all 192 trials. The live display always uses the selected calculation.'])
let active
export function cancel(){
  if(active){active.worker.terminate();active.done(null);active=null}
}
export function compute(p){
  cancel()
  p.model='Research 042 · historical portal · March 2026'
  return new Promise((resolve,reject)=>{
    const worker=new Worker(new URL('./portal-worker.js',import.meta.url),{type:'module'})
    active={worker,done:resolve}
    function finish(result,error){
      if(active?.worker!==worker)return
      worker.terminate();active=null
      if(error)reject(Error(error));else resolve(result)
    }
    worker.onmessage=({data})=>finish(data.result,data.error)
    worker.onerror=e=>finish(null,e.message||'Portal worker failed to load.')
    worker.postMessage(p)
  })
}
export const references=['Frozen memory','Free copy','No-turn twin','Norm vs twin','Shell vs twin','Log ratio vs twin']
export const headings=['Free after cut','Shared replay']
const sci=x=>!x?'0':Math.abs(x)<.0001?x.toExponential(2):Number(x.toPrecision(5)).toString()
const fine=x=>x===0?'0':x.toExponential(5)
const deg=x=>(x*180/Math.PI).toFixed(2)+'°'
const hit=n=>n<0?'None':'#'+n
export const start=p=>['carrier-study','channel-swap'].includes(p.view)?23:p.view==='clock-test'?11:p.view==='reset-test'?3:p.view==='portal'?(p.start==='flip'?2:32):p.view==='stability'?[20,20,0][p.slice]:p.view==='phase-probe'?Math.min(64,p.steps):256
export const presetsByKey={
 normOnly:{mask:1},shapeOnly:{mask:2},whole:{mask:15},phases:{mask:12},
 original:{...defaults,steps:6000,start:'standard'},unplug:{alpha:0,mk:0},
 signflip:{...defaults,alpha:0,mk:0,start:'flip',steps:128},
 turn:{change:'turn',amount:.05},mirror:{change:'mirror'},conjugate:{change:'conjugate'},scale:{change:'scale',amount:.05},
 resetProbe:{change:'turn',amount:.05,steps:512,floor:1e-12,route:'both'},
 short:{suite:'cut',write:64,amount:.025,floor:1e-9,reading:1,age:4,sourceMode:'open'},
 common:{suite:'replay',write:64,amount:.05,floor:1e-9,reading:2,age:4,sourceMode:'open'}
}
export function sync(pick){
  if(pick('change'))pick('amount').disabled=!['scale','turn'].includes(pick('change').value)
  if(pick('suite')){
    const replay=pick('suite').value==='replay'
    pick('reading').options[1].disabled=replay
    if(replay&&pick('reading').value==='1')pick('reading').value=2
    pick('age').disabled=replay
  }
}
export function ui({select,field,pair,head,btn,note,row,block,large}){
 const choose=(k,t,entries)=>select(k,t,entries.map((s,i)=>[i,s]))
 const floor=v=>field('floor','Threshold',v,1e-14,1)
 const cohort=()=>select('grid','Preparations',[['both','Both grids · 192'],['original','Original · 96'],['fresh','Fresh · 96']])
 const release=()=>pair(field('write','Write ticks',64,1,512,1),field('amount','Turn ± rad',.025,.0001,.09))+
     select('floor','Memory threshold',[[1e-9,'10⁻⁹ · original'],[1e-10,'10⁻¹⁰'],[1e-11,'10⁻¹¹'],[1e-12,'10⁻¹²'],[1e-13,'10⁻¹³'],[1e-14,'10⁻¹⁴ · exploratory']])
 const presets={
   'carrier-study':()=>cohort()+head('Keep from B')+choose('mask','Other factors come from the twin',carrierNames)+
     pair(btn('normOnly','Norm'),btn('shapeOnly','Ratios'))+pair(btn('whole','Full'),btn('phases','Phases'))+
     head('Write and release')+release()+pair(btn('cut','At reset'),btn('carrierPeak','Peak |ΔM|'))+
     btn('swapStudy','Swap channels 0 ↔ 2')+
     note('The swap study starts from relative magnitudes alone. Both links stay off.'),
   'channel-swap':()=>cohort()+select('precision','Memory calculation',[['paired','Paired update'],['direct','Direct subtraction']])+
     head('Jump to a peak')+btn('peak0','Original order')+btn('peak1','Swapped order')+btn('peak2','Maximum separation')+
     pair(btn('cut','At reset'),btn('early','First tick'))+head('Write and release')+release()+
     btn('carrierStudy','‹ Relative magnitudes')+note('Only the values trade places. The channel coefficients stay fixed.'),
   portal:()=>head('Starting pair')+select('start','Preparation',[['standard','Historical · conjugate'],['flip','Sign reversal · (1, i, 1)']])+
     pair(field('alpha','Gain α',.03,0,.1),field('damping','Damping',.8,.5,.95))+
     pair(field('tk','Throat spring',.3,0,.3),field('mk','Mutual spring',.1,0,.15))+
     field('steps','Ticks',6000,4,6000,1)+pair(btn('original','Historical'),btn('unplug','Both links off'))+
     btn('signflip','Try sign reversal')+head('Inspect')+pair(btn('early','First tick'),btn('late','Last tick'))+
     note('Two historical states. The Observatory keeps its own shared state.'),
   stability:()=>head('Historical slices')+choose('slice','Vertical axis',['Damping','Gain α','Mutual spring'])+
     note('Throat strength runs horizontally. Unvaried controls stay at α 0.03, mutual 0.10 and damping 0.80.')+
     head('Inspect a setting')+btn('replayCell','Open selected pair ↗')+btn('escape','Next escape')+
     btn('fallback','Next fallback')+head('Map key')+note('○  Shared by all three slices')+note('*  Correlation fallback')+
     note('Select a cell or use the playback controls. Each display covers 35 settings.'),
   'phase-probe':()=>head('Change A once')+select('change','Intervention',Object.entries(changes))+
     field('amount','Radians or fractional change',.05,-.95,3.141593)+select('route','Incoming path to B',Object.entries(routes))+
     pair(floor(1e-12),field('steps','Ticks',512,4,3000,1))+pair(btn('turn','Turn +0.05'),btn('mirror','Reflect'))+
     pair(btn('conjugate','Conjugate'),btn('scale','Scale +5%'))+btn('response','First B response')+
     btn('retain','Test memory ↗')+note('Δ compares B with the same unmodified pair. A settles for 3,000 ticks before the change.'),
   'clock-test':()=>btn('returnMemory','‹ Memory comparison')+btn('resetStudy','Memory reset ↗')+head('Four write durations')+
     pair(field('base','First W',62,1,509,1),field('lag','Read lag',256,0,512,1))+
     pair(field('amount','Turn ± rad',.025,.0001,.09),floor(1e-9))+
     note('Columns are the age of B’s saved state. Rows count ticks after A turns and before disconnection.')+
     head('Prediction')+btn('aligned','Next aligned copy')+note('W + age must be divisible by four for the triple-angle forcing to match.'),
   'reset-test':()=>btn('returnMemory','‹ Memory comparison')+btn('clockStudy','Clock alignment ↗')+btn('carrierStudy','Carrier study ↗')+head('Erase at disconnection')+
     choose('measure','Readout',['Memory','Shell position'])+choose('branch','Signed differences',['Intact','One reset','Repeated reset','Memory and Ω'])+
     pair(field('write','Write ticks',64,1,512,1),field('amount','Turn ± rad',.025,.0001,.09))+floor(1e-9)+
     pair(btn('cut','At reset'),btn('firstFull','First full'))+pair(btn('lastFull','Last full'),btn('lag','Lag 256'))+
     note('Both resets memory and Ω together. Each trace is compared with a disconnected no-turn twin.'),
   'after-link':()=>head('Investigations')+btn('clockStudy','Clock alignment ↗')+btn('resetStudy','Memory reset ↗')+
     pair(btn('carrierStudy','Carriers ↗'),btn('swapStudy','Swap ↗'))+
     head('Write and release')+select('suite','After writing',[['cut','Both links off · 96'],['replay','Shared replay · 128']])+
     select('sourceMode','During writing',[['open','Live donor'],['blocked','Blocked control'],['foreign','Foreign replay']])+
     pair(field('write','Write ticks',64,1,512,1),field('amount','Turn ± rad',.025,.0001,.09))+
     head('Read B')+choose('reading','Reference or contrast',references)+pair(floor(1e-9),field('age','Copy age',4,1,4,1))+
     pair(btn('short','96 cases'),btn('common','128 cases'))+pair(btn('cut','Cut point'),btn('lag','Lag 256'))+
     note('The trace begins when new donor input ends. Each foreign control uses two tape signs.')
 }

 function render(view,d,i,v,p){
   const r=d.rows[i],time='Tick '+r[0]
   if(view==='carrier-study'){
     const n=d.N,maskName=carrierNames[p.mask]
     const range=a=>a.length?(a.at(-1)-a[0]+1===a.length?a[0]+'–'+a.at(-1):a.length+' ticks'):'—'
     return {out:block('Signed ΔM · lag '+i,large(sci(r[1]))+note(maskName)+
       row('Same sign',r[2]+' / '+n)+row('Opposite',r[3]+' / '+n)+row('Unresolved',r[4])+row('Threshold',sci(p.floor)))+
       block('All '+n+' cases',row('Same at ticks',range(d.full))+row('Opposite',range(d.reverse))+
         row('Error vs full',d.error==null?'—':Number((d.error*100).toPrecision(7))+'%')+note('Relative L² error over all memory traces.'))+
       block('Intact B at the cut',row('Ratio vs before',d.cutPre+' / '+n)+row('Ratio vs twin',d.cutTwin+' / '+n)+
         note('Read −sign of Δ log ratio at 10⁻⁹. This requires a reference.')),
       caption:maskName+'  ·  lag '+i,extra:'All carriers at lag '+i,
       hint:['Pick a cell to keep its row and column. Each number is the median memory difference × turn sign.',
         'The band spans every signed case. The line follows the median. The memory threshold affects counts only.',
         'Each dot compares the intact ratio with its pre-turn value. The shaded band marks ±10⁻⁹.'][v]}
   }
   if(view==='channel-swap'){
     const n=d.N, names=['Original','Swapped','Gap']
     const unique=d.timing.map((x,k)=>row(names[k]+' #'+x.t,x.unique+' / '+n)).join('')
     const ties=d.timing.map(x=>x.ties).join(' / ')
     return {out:block('Gain · lag '+i,large(r[11]==null?'—':r[11].toFixed(4)+'×')+
       row('Original ΔM',fine(r[1]))+row('Swapped ΔM',fine(r[2]))+row('Gap',fine(r[3]))+row('Raw twin shift',fine(r[8])))+
       block('Unique peaks',unique+row('Ties in order',ties))+
       block('Stronger · same sign',row('After the cut',d.stronger.toLocaleString('en-US')+' / '+(n*256).toLocaleString('en-US')))+
       block('Above '+sci(p.floor),row('Original',r[12]+' / '+n)+row('Swapped',r[13]+' / '+n)+row('Gap',r[14]+' / '+n))+
       block('Smallest peak margins',d.timing.map((x,k)=>row(names[k],sci(x.minGap))).join('')+
         note('Minimum over trials of the peak minus its runner-up in absolute units. Zero indicates a tie.')),
       caption:(p.precision==='paired'?'Paired':'Direct')+' · '+n+' cases · lag '+i,extra:'Trials & peaks · lag '+i,
       hint:['Each row magnifies the top of its own absolute median trace. Select a tick to inspect it below.',
         'Signed memory is (B − own twin) × turn sign. Gap is swapped minus original, calculated within each trial.',
         'Each order subtracts its own unturned twin. J agrees at the cut. The next oscillator update can separate it.',
         'Every trial votes for its own peak. Exact ties count at every tied tick. Unique counts appear at right.',
         'Unturned controls only. This raw memory shift is removed from the comparison between orders.'][v]}
   }
   if(view==='clock-test'){
     const k=4-r[1]%4
     return {out:block('Predicted wins',large(d.wins+' / 192')+row('Tied minima',d.ties)+note('Each start is scored once per duration, before testing turn signs.'))+
       block('Write '+r[1]+' · age '+r[2],row('Predicted age',k)+row('Total gap',r[3])+row('Remainder',r[3]%4)+
       row('Best copy',r[7]+' / 48')+row('Median error',sci(r[5]))+row('Max error',sci(r[6])))+
       block('Turn signs',row('Correct',r[9]+' / 96')+row('Unresolved',r[10])+row('Wrong',r[11])+note('All copies use the same threshold.')),
       caption:'Lag '+p.lag+'  ·  W '+r[1]+'  /  age '+r[2],extra:'All copy tests',
       hint:'Mint outlines mark the predicted age. Select any cell to compare its error with direction recovery.'}
   }
   if(view==='reset-test'){
     const names=['Intact','Once','Repeated','Both'],j=p.branch
     return {out:block('One reset · lag '+i,large(r[2]+' / 96')+row('Unresolved',r[6])+row('Wrong',96-r[2]-r[6])+
       row('First full lag',d.full[0]??'—')+row('Last full lag',d.full.at(-1)??'—')+row('Full lags',d.full.length))+
       block('Correct turns',names.map((n,k)=>row(n,r[1+k]+' / 96')).join(''))+
       block(names[j]+' · median',row('+ turn',sci(r[13+j]))+row('− turn',sci(r[17+j]))+row('Median |Δ|',sci(r[9+j]))+
       row('Max M fit error',sci(d.residual))+note('M fit compares one reset with the weighted history of normalized J.')),
       caption:'Lag '+i+'  ·  '+(p.measure?'Shell':'Memory')+'  /  96 trials',extra:'Trials at lag '+i,
       hint:['Read B after each free tick. The fourth control resets the oscillator vector and memory at the cut.',
         'Signed medians for '+names[j]+' · asinh(Δ / threshold). Dashed lines mark the threshold.',
         'Median distance from the twin · asinh(|Δ| / threshold). The dashed line marks the threshold.'][v]}
   }
   if(view==='portal'){
     const both=(s,k)=>row(s,sci(r[k])+' / '+sci(r[k+1]))
     const out=block('Center score · s'+r[7],large(r[5].toFixed(5))+row('Cancellation',sci(r[6]))+row('J sum',sci(r[22]))+
        row('Weighted norm',sci(r[18])))+
       block('Machine A / B',both('J',1)+both('Height',3)+both('Norm',8)+both('Gate',10)+both('Memory',12)+both('Intrinsic',14))+
       block('Full run',row('First sign flip',hit(d.reversal))+row('s5 samples',d.s5+' / '+p.steps)+row('Late score',sci(d.mean))+
        row('Late SD',sci(d.sd))+note('Late values use up to 1,000 final ticks. Cancellation can stay perfect even with both links off.'))
     return {out,caption:time+' / '+p.steps+'  ·  '+(!p.alpha&&!p.mk?'Links off':p.start==='flip'?'Fresh pair':'Historical pair'),extra:'Complex states',
       hint:['Hands show the triad bearings. The outer ticks mark the common counter. The lower scale tracks shell height.',
       'The shaded band spans ±0.3 around ln φ. A shell can leave the band while the signed products stay opposite.',
       'Solid traces show J. A sign change on both sides preserves their opposition.'][v]}
   }
   if(view==='stability'){
     const t=d.cells[i]
     const out=block('Cell '+r[0]+' · '+r[1]+' '+(r[1]===1?'slot':'slots'),large(t.regime)+
       row('Throat / mutual',t.tk+' / '+t.mk)+row('Gain / damping',t.alpha+' / '+t.damping)+row('Both near',sci(t.near*100)+'%')+
       row('Opposed',sci(t.opposed*100)+'%'))+
       block('Last 1,000 samples',row('Center score',sci(t.energy))+row('Score CV',sci(t.cv))+row('Drift',sci(t.drift))+
       row('Correlation',t.fallback?'−1 fallback':sci(t.corr))+note(t.fallback?'J was nearly constant. The scanner substituted −1.':'Sampled before each update.'))+
       block('Stable counts',row('This slice',d.sliceStable+' / 35')+row('Run slots',d.stable+' / '+d.slots)+
       row('Distinct',d.uniqueStable+' / '+d.unique)+row('Fallbacks',d.fallbacks+' / '+d.unique))
     return {out,caption:axisLabels[p.slice]+' × throat  ·  3,000 ticks',extra:'All 105 slots',
       hint:'Click a cell to inspect it. Rings mark shared settings and * marks fallback correlations. Trace index = cell number.'}
   }
   if(view==='phase-probe'){
     const out=block('Change in B',large(sci(r[7]))+note('Distance between oscillator vectors')+
      row('Δ norm',sci(r[1]))+row('Δ shell',sci(r[2]))+row('Δ memory',sci(r[3]))+row('Δ bearing',sci(r[4])))+
      block('Change in A',row('Initial turn',deg(Math.atan2(Math.sin(d.changed-d.initial),Math.cos(d.changed-d.initial))))+
      row('Δ J',sci(r[8]))+row('Δ proximity',sci(r[9]))+row('Δ density',sci(r[10])))+
      block('First above '+sci(p.floor),row('A proximity',hit(d.firstGate))+row('B vector',hit(d.first))+
      row('B shell',hit(d.firstShell))+row('Peak distance',sci(d.peak))+note('Each input at tick n acts on B at n + 1.'))
     return {out,caption:changes[p.change]+'  ·  '+routes[p.route]+'  /  '+time,extra:'Paired states',
       hint:['The reflected triad keeps the same signed product. A small rotation can change it and reach B through the shell.',
        'Each path shows the input difference admitted to B at this tick. Blocked paths use the unmodified tape.',
        'Each trace has its own vertical range. A shared time cursor marks the current tick.'][v]}
   }
   const score=(n)=>n==null?'—':n+' / '+d.N
   return {out:block('Correct direction',large(score(r[1]))+row('Wrong',r[3])+row('Unresolved',r[2])+row('Origin kept',score(r[4]))+row('Both',score(r[5])))+
      block('Memory references',row('Frozen',score(r[12]))+(!d.replay?row('Free copy',score(r[13])):'')+row('No-turn twin',score(r[14])))+
      block('At lag '+i,row('Median + turn',sci(r[6]))+row('Median − turn',sci(r[7]))+row('Threshold',sci(p.floor))+
       row('Last perfect lag',d.last<0?'None':d.last+(d.last===d.tail?'*':''))+
       note('The last perfect sample can follow a gap. * marks the end of the test. No noise added.')),
      caption:'Lag '+i+'  ·  '+references[p.reading]+'  /  '+d.N+' trials',extra:'Trials at lag '+i,
      hint:['Compare the same B with each reference. Select a column to inspect a different delay.',
        'The median change for each turn is scaled symmetrically around zero. Dashed lines mark the detection threshold.',
        'Each mark is one trial. Its color shows whether the fixed sign rule reads the assigned turn.'][v]}
 }
 return {presets,render}
}
export function details(d,i){
 if(!d.trials)return d.detail
 return {columns:d.trialColumns,rows:d.trials.map(({info,values})=>[...info,i,...values.map((a,j)=>d.replay&&j===1?null:a[i]),...(d.provenance||[])])}
}
