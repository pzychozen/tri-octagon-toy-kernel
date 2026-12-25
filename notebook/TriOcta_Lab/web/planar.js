import {angles,couplings,fields,projection,prepare,calculate} from './planar-math.js'
import {fmt} from './seed-plots.js'
export const views=['planes','growth','matching','saturation']
export const titles=['Geometry scan','Growth comparison','Seed matching','Saturation check']
export const actions=['Inspect cell','Compare growth','Match seeds','Trace amplitude']
export const panels={
 planes:['Geometry map','Threshold curves','100 seed labels'],
 growth:['Late growth','Energy / α²','Initial scaling','Energy audit'],
 matching:['Paired ranks','Shared multiplier','Rank changes','Held-out matches'],
 saturation:['Amplitude & limit','Growth rate','With & without damping']
}
export const traces={
 planes:{'Regime by seed':[[1,'0 stable · 1 amplified · 2 runaway']],'Endpoint logs':[[2,'Energy'],[3,'Trace'],[4,'CTT max']]},
 growth:{'Late growth':[[1,'log₁₀ late gain']],'Initial scaling':[[2,'log Q₅₀'],[3,'log Q₁₀₀']],'Energy / α²':[[4,'log K']],'Energy audit':[[5,'Stored log'],[6,'Valid log']]},
 matching:{'Rank by seed':[[1,'Before'],[2,'After']],'Energy ranks':[[3,'Before'],[4,'After']],'Multiplier':[[5,'After / before']],'Residual':[[6,'Relative error']],'Credit':[[15,'Held out']]},
 saturation:{'Amplitude':[[2,'A'],[3,'Limit'],[4,'Threshold']],'Growth rate':[[6,'dA/dt']],'Linear only':[[5,'Linear']],'Distance':[[7,'|A − limit|']]}
}
const archive='Research 041 · March 12, 2026. Each angle and coupling has seeds 1–100. The lower chart and playback step through seed IDs, not elapsed time. The archive contains checkpoint summaries. No solver runs here. The angle belongs to the historical two-field experiment.'
export const guides=[
 [archive,'Select a cell to inspect its 100 runs. Colors in the seed display identify the original labels. The event selector counts runaway alone or both amplified and runaway. No classification is inferred from missing equations.',
 'For each angle, the first two samples that bracket a given fraction determine the straight-line interpolation. The bracket shows the actual resolution. A blank means no crossing in the archive. The proposed projection α cos θ places all orthogonal points at zero. Thresholds remain labelled in raw α.'],
 [archive,'Late gain is E₁₀₀ / (4 E₅₀). One follows a quadratic reference between these two checkpoints. K = E₁₀₀ / α². Qₜ = Eₜ / [E₀ (t / 0.0002)²]. The timing of the exported E₀ is uncertain. These ratios test scaling at recorded points. Continuous evolution is unknown.',
 'The lines join medians at measured couplings. The bands span the 10th through 90th percentiles. The selected angle’s individual seed appears as a white ring. In the audit plot, the stored log includes the original −30 entry. Positive-only logs omit that row. The negative energy at 0°, α = 0.23, seed 26 remains in the raw export and the archived runaway count.'],
 [archive,'By default each seed supplies a pair at times 50 and 100. Across couplings, both readings come from time 100 at the selected angle. IDs pair the records. Reusing a seed can preserve a scale or a separable component. These measurements alone cannot establish information exchange or learned memory.',
 'Ranks use ascending unrounded values within the valid pairs. Ties receive their mean rank. A relative range ≤ 10⁻¹⁰ is treated as flat. Matching is disabled for flat readings. Each plot omits invalid values independently. The spectral peak is the recorded SpecPeak_tr column. Its units are unspecified and all top-mode columns are empty.',
 'Rank changes shows the observed ranks. The side panel also asks what would happen if just the selected final reading were its earlier value times the group median multiplier. All other readings stay fixed. The three if_scaled CSV columns record that hypothetical calculation separately.',
 'The shared scale is the median of after / before. Relative residual is ratio / median − 1. Agreement uses absolute residual ≤ 10⁻¹². The multiplier plot floors absolute residuals at 10⁻¹⁶ for display only. Select seed 5 to see the exception at 45°, α = 0.20.',
 'For individual matching, calibrate one multiplier from the median log ratio of 20 known pairs. Identify each remaining query by the nearest scaled earlier log value. Tied candidates share credit. The fixed split calibrates seed IDs divisible by five. Invalid pairs drop out before calibration. Precision settings apply to matching only.',
 'Repeated splits draw 20 calibration IDs and permute the remaining queries for a control. The shuffle seed controls a reproducible browser sequence, independent of the Python notebook. Repeated splits reuse this sample. Compare other couplings before drawing conclusions.'],
 ['Independent reference for §5. The real scalar obeys dA/dt = λA − γA³, with λ = αG − λ₀ and γ > 0. G = cos θ is a hypothesis. Manual G replaces the angle rule. The controls are illustrative, without a fit to the GPU runs.',
 'For positive initial amplitude, a positive λ leads to √(λ/γ). Otherwise A decays to zero. An exact zero start remains zero. The plot evaluates the closed solution for A², including the neutral case. The linear comparison drops the cubic term.',
 'First hit means the first time A is at or above your threshold in the selected horizon. A finite crossing can occur below a stable limit. This equation cannot diverge at fixed finite parameters. Playback has 400 equal time intervals.']
]
let cache
export async function compute(p,api){
 if(p.view!=='saturation'&&!cache)cache=prepare(await api('api/dual-planes'))
 return calculate(cache,p)
}
const val=(x,n=5)=>x==null?'—':fmt(x,n)
const exact=x=>x==null?'—':Number(x.toPrecision(13)).toString()
const mult=x=>x==null?'—':Number(x.toPrecision(7))+'×'
const rank=(a,b)=>a==null||b==null?'—':a+' → '+b
export function ui({select,field,pair,head,btn,note,row,block,large}){
 const choice=(name,label,v)=>select(name,label,v.map(x=>[x,name==='deg'?x+'°':x.toFixed(2)]))
 const geometry=()=>pair(choice('deg','Angle θ',[45,0,90]),choice('alpha','Coupling α',[.2,...couplings.filter(v=>v!==.2)]))
 const go=(k,t)=>btn('goto'+k,t+' ↗')
 const jump=()=>head('Inspect seed')+pair(btn('s24','Seed 24'),btn('s5','Seed 5'))
 const presets={
   planes:()=>geometry()+select('event','Event',[['runaway','Runaway'],['both','Amplified or runaway']])+
     select('axis','Curve axis',[['raw','Coupling α'],['cos','Projected α cos θ']])+
     head('Explore cell')+go('growth','Compare growth')+go('matching','Match seeds')+go('saturation','Scalar reference')+
     note('24 measured cells · 100 seeds each. Click a cell or a seed. The lower axis follows seed ID.'),
   growth:()=>geometry()+head('Reference cases')+btn('orthogonal','Orthogonal · α = 0.23')+btn('flagged','Inspect flagged seed 26')+
     btn('mixed','Mixed · α = 0.20')+head('Checkpoint data')+go('planes','Geometry scan')+go('matching','Seed matching')+
     note('Only positive energy enters growth ratios. Energy audit shows both the stored and valid-only logs.'),
   matching:()=>geometry()+select('signal','Readout',Object.entries(fields))+
     select('compare','Compare',[['time','t = 50 → 100'],['coupling','Two couplings · t = 100']])+
     choice('other','Earlier coupling α',[.11,...couplings.filter(v=>v!==.11)])+jump()+btn('exception','Next scale exception')+
     head('Held-out matching')+select('precision','Precision',[ [0,'As exported'],[4,'4 significant digits'],[3,'3 significant digits'] ])+
     pair(field('splits','Splits',200,1,1000,1),field('shuffle','Shuffle seed',41,0,999999,1))+
     btn('repeat','Run 1,000 splits')+go('planes','Geometry scan')+go('growth','Compare growth'),
   saturation:()=>pair(field('alpha','Coupling α',.2,0,.5),choice('deg','Angle θ',[45,0,90]))+
     select('law','Geometry rule',[['cos','G = cos θ'],['custom','Manual G']])+
     pair(field('gain','Manual G',1,0,2),field('loss','Loss λ₀',.1,0,1),field('gamma','Cubic γ',.01,.0001,1),
       field('initial','Start A₀',.1,0,10),field('bound','Threshold',1,.001,100),field('horizon','Time span',100,1,200))+
     head('Reference cases')+btn('rise','Growth to a limit')+btn('neutral','Neutral λ = 0')+btn('decay','Orthogonal decay')+btn('hit','First threshold hit')+
     note('Illustrative scalar controls · no fit to the archived runs.')
 }
 function render(view,d,i,mode,p){
   const r=d.rows[i],h=d.current?.runs[i]
   const loc=p.deg+'°  ·  α '+Number(p.alpha.toFixed(5))
   let caption=loc+'  ·  seed '+(i+1),hint='',out='',extra=''
   if(view==='planes'){
     const c=d.current,q=d.curves.find(e=>e.deg===p.deg)
     const hits=p.event==='runaway'?c.counts[2]:100-c.counts[0]
     out=block('Selected event',large(hits+' / 100')+row('Stable',c.counts[0])+row('Amplified',c.counts[1])+row('Runaway',c.counts[2]))+
       block('50% crossing · '+p.deg+'°',row('Bracket',q.mid==null?'Unreached':q.lo+' – '+q.hi)+row('Estimate',val(q.mid))+
        row('Projected',q.mid==null?'—':val(projection(q.mid,p.deg)))+row('10% / 90%',val(q.q10,3)+' / '+val(q.q90,3))+note('Linear interpolation between samples.'))+
       block('Seed '+h.seed,row('Archive label',h.regime)+row('Energy 100',multValue(h.E_tr_100))+row('Peak 100',multValue(h.SpecPeak_tr_100))+
         row('Trace RMS',multValue(h.Tr_rms_100))+row('CTT max',multValue(h.CTT_max_100))+(!h.valid?note('Negative energy · check source'):''))
     extra='24 cells & thresholds'
     hint=['Select a measured cell. The strip below the map shows its 100 seeds in ID order.',
       d.projected?'All 90° samples project to zero. The other angles use α cos θ.':'The dashed line marks 50%. Rings mark interpolated crossings. Select a point to inspect it.',
       'The grid follows seed IDs from left to right. Pink outlines flag invalid energy.'][mode]
   }else if(view==='growth'){
     const c=d.current
     out=block('Late gain · seed '+h.seed,large(mult(r[8]))+row('E₅₀',multValue(h.E_tr_50))+row('E₁₀₀',multValue(h.E_tr_100))+
       row('Archive',h.regime)+note(h.valid?'One follows quadratic growth.':'Invalid negative energy. Ratios omitted.'))+
       block('Scaling',row('E₁₀₀ / α²',multValue(h.K))+row('Q₅₀',val(h.Q50))+row('Q₁₀₀',multValue(h.Q100))+row('Cell median gain',mult(c.late[1])))+
       block('Energy audit',row('Positive',100-c.invalid+' / 100')+row('Stored log median',val(c.logEtr100[1]))+row('Valid log median',val(c.logE[1]))+note('Archive labels stay fixed.'))
     hint=['E₁₀₀ / (4 E₅₀) · bands span 10–90%. The ring follows the selected seed.',
      'E₁₀₀ / α² · compare scaling across couplings. Only valid positive energies contribute.',
      'Q = Eₜ / [E₀ (t / Δt)²] · each point represents one seed. The dashed line marks 1.',
      'Stored log₁₀ E₁₀₀ and valid-only readings. Pink marks the invalid entry when present.'][mode]
     extra='Growth by cell'
   }else if(view==='matching'){
     const a=d.pair,b=d.energy,c=d.cal
     caption=(d.time?loc+' · t 50 → 100':p.deg+'° · α '+p.other+' → '+p.alpha)+' · seed '+(i+1)
     const identity=block('Seed '+(i+1)+' · '+fields[p.signal],row('Rank',rank(r[1],r[2]))+row('Scale',exact(r[5]))+
      row('Relative error',r[6]==null?'—':r[6].toExponential(2))+row('Energy rank',rank(r[3],r[4]))+row('Energy scale',mult(r[8]))+row('Before',multValue(r[9]))+row('After',multValue(r[10])))
     const matching=c.flat?block('Flat readout',note('Matching is disabled because one checkpoint has no distinguishable spread.')):block('Calibration · fixed split',row('Correct',short(c.hits)+' / '+c.n)+row('This seed',r[13])+
       (r[13]==='test'?row('Prediction',r[14]??(r[16]+' tied'))+row('Credit',short(r[15])):'')+note('Seed IDs divisible by five calibrate the scale.'))+
       block(p.splits+' random splits',row('Mean correct',val(c.mean,2)+' / '+c.n)+row('Shuffled',val(c.shuffled,2))+row('Range',short(c.low)+' – '+short(c.high)))
     const scores=block('Exact rank matches',large(a.same==null?'Flat':a.same+' / '+a.ids.length)+row('Spearman ρ',val(a.rho,6))+row('Energy matches',b.same==null?'Flat':b.same+' / '+b.ids.length))+
       block('Shared multiplier',row('Median',exact(a.scale))+row('Within 10⁻¹²',a.common+' / '+a.ids.length)+note('Relative tolerance · full precision'))
     const trial=mode===2&&r[27]!=null?block('If only seed '+(i+1)+' followed the scale',row('New endpoint',multValue(r[25]))+row('New rank',r[26])+row('All matches',r[27]+' / '+a.ids.length)+note('Hypothetical · other endpoints fixed.')):''
     out=mode===3?matching+identity:trial+scores+identity
     extra='Calibration splits'
     hint=['Compare seed ranks before and after. Click either panel to follow a seed. A diagonal preserves the order.',
      'Absolute relative deviation from the median multiplier. The display floor is 10⁻¹⁶. Select a point to inspect it.',
      'The lines show recorded ranks. Measurements also show what would happen if only the selected seed followed the median scale.',
      'Fixed split · every fifth seed calibrates a multiplier. The measurements compare repeated splits with shuffled identities.'][mode]
     if(d.time===false&&p.other===p.alpha)hint='Same-cell control · both measurements use the same endpoint.'
     if(a.ids.length<100)hint+=' Invalid pairs omitted.'
   }else{
     caption='Scalar reference  ·  t = '+val(r[1],2)
     out=block('Amplitude A',large(val(r[2],6))+row('Growth rate',val(r[6],5))+row('λ',val(d.lambda,6))+row('G',val(d.gain,5)))+
       block('Long-time limit',row('From this start',val(p.initial?d.limit:0))+row('Zero solution',d.lambda>0?'Unstable':d.lambda===0?'Nonlinear decay':'Stable')+note('For γ > 0 the scalar remains bounded.'))+
       block('Finite threshold',row('Threshold',val(p.bound,3))+row('First hit',d.crossing==null?'None in span':val(d.crossing,4))+row('Linear only',multValue(r[5]))+
       note('λ = αG − λ₀. The geometry rule is a hypothesis.'))
     hint=['The amplitude approaches an equilibrium. The threshold is an independent observation.',
      'Arrows indicate the sign of dA/dt. The filled marker follows the current amplitude.',
      'Log amplitude · dropping the cubic term changes the outcome. The linear curve is a comparison only.'][mode]
     extra='Reference parameters'
   }
   return {out,caption,hint,extra}
 }
 return {presets,render}
}
const short=x=>Number(x.toPrecision(5)).toString()
const multValue=x=>x==null?'—':Math.abs(x)>=1e6?x.toExponential(4):short(x)
export const settings={
 orthogonal:{deg:90,alpha:.23},flagged:{deg:0,alpha:.23},mixed:{deg:45,alpha:.20},repeat:{splits:1000},
 rise:{law:'cos',alpha:.2,deg:45,loss:.1,gamma:.01,initial:.1,horizon:100,bound:1},
 neutral:{law:'cos',alpha:.1,deg:0,loss:.1},decay:{law:'cos',deg:90,loss:.1}
}
