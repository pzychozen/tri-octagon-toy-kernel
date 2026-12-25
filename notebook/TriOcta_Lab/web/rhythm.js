import {bearings,attractors,phaseStudy} from './rhythm-math.js'
import {fmt} from './seed-plots.js'

export const rhythmViews=['harmonics','attractors','averaging']
export const titles=['Harmonics','Reciprocal map','Phase averaging']
export const actions=['Read directions','Iterate pair','Trace phase']
export const guides=[
 ['Each real or imaginary channel triple is projected perpendicular to (1, 1, 1), exactly as in Half-turn. Its direction θ comes from (a−b)/√2 and (a+b−2c)/√6. A relative projected length at or below 10⁻¹⁰ leaves a gap. The angle belongs to one projected vector. Fingerprint measures three individual phases.',
  'The other choices read the recorded clock 2π × phi_index / d24_steps or the phase of one channel Ω. A zero channel has undefined phase. Only the projections use the relative length test.',
  'The marker exp(imθ) turns m times per revolution. Its change over the selected lag is half the unit-circle chord, from 0 for identical readings to 1 for opposite readings. A half-turn reverses odd markers and preserves even ones. The white ring locates the prior marker.',
  'Summary medians use the last selected number of available comparisons, excluding gaps. The 24-sample history follows the cursor. SIMS replays Research 032 at g = 0.6668, ε = 0.0002 and λ = 0.001. Observatory reconstructs Ω from your saved magnitudes and phases.',
  'The sampling comparison uses twelve full-circle ticks u and the paper’s π-coordinate x = u/2. At the ticks cos(12u) is constant, while cos(12x) = cos(6u) alternates. This is a reference calculation independent of the trajectory.'],
 ['Iterate f(x) = (Ax⁴ + Bx² + 1)/(x⁴ + Bx² + A) and its partner from 1/x₀. Each orbit is computed separately. Their product should remain one up to rounding. The diagonal marks f(x) = x. Flow lab also studies output levels ±1, a different test.',
  'For positive x with 1 < A < 5 and B ≥ 0 the map increases. With y = x + 1/x the additional roots satisfy y² + (1−A)y + B−A−1 = 0. Two attracting reciprocal roots exist when 3A > B + 5. Otherwise x = 1 attracts from both sides, with unit slope at equality.',
  'On the log plot, zero corresponds to x = 1. A vertical leg applies the function, a horizontal leg returns to the diagonal. Tap the plot to pick x₀. The basin panel places starting values on a logarithmic axis. Arrival is the first iterate within 10⁻⁶ of the predicted limit. Extreme closeness to a repelling root can expose rounding.'],
 ['This is the independent scalar equation κ̇ = Aκᵖ(1 + η cos 12φ), φ̇ = γκ with p = 12/π. The π circuit has six modulation cycles. The drawing uses azimuth u = 2(φ−φ₀) so one circuit fills the dial. The twelve sectors begin at the initial phase.',
  'For unwrapped travel s, Y = κ^(2−p) decreases by (p−2)A/γ times the integral of 1 + η cos 12φ over s. Every completed π circuit subtracts exactly (p−2)Aπ/γ. The residual compares Y with the unmodulated line at equal travel. The last partial circuit is kept separately.',
  'Equal-angle averaging weights each angle equally. Time averaging weights it by dt = dφ/(γκ). The two means use all travel from the start to the cursor. At zero travel both are undefined. The timeline is indexed by phase samples, with the observation cutoff inserted when reachable.',
  'T* is the time where Y reaches zero and κ diverges. We bracket this phase and use 16-point Gauss–Legendre integration with extra resolution near the endpoint. T₀ is the divergence time without modulation. All settings here diverge eventually. These times apply only to the scalar model.']
]
export const displays={
 harmonics:['Harmonic dials','Projection & reversal','Twelve clock ticks'],
 attractors:['Paired iteration','Basins of attraction'],
 averaging:['Rosette & dwell','Circuit averages','Transformed Y','Complete circuits only']
}
export const metrics={
 harmonics:{'24 updates':[[6,'cos 3θ'],[9,'cos 6θ'],[12,'cos 12θ']],'Marker change':[[8,'m = 3'],[11,'m = 6'],[14,'m = 12']],'All cosines':[[6,'m = 3'],[9,'m = 6'],[12,'m = 12']],'Direction':[[3,'cos θ'],[4,'sin θ']],'Relative length':[[2,'Projected']]},
 attractors:{'Paired values':[[1,'x'],[2,'Partner']],'Log coordinates':[[3,'log x'],[4,'log partner']],'Distance to limit':[[6,'Error']],'Product error':[[5,'|xy − 1|']],'Local slope':[[7,'Derivative']]},
 averaging:{'Cumulative means':[[8,'Angle'],[9,'Time']],'Modulation':[[7,'cos 12φ']],'Transformed Y':[[5,'Y']],'Circuit residual':[[10,'Residual']],'Curvature':[[6,'κ']],'Elapsed time':[[2,'Time']]}
}
export function rhythmUI({select,field,pair,head,btn,note,row,block,large}){
 const presets={
  harmonics:()=>select('source','Trajectory',[['sims','SIMS · Research 032'],['live','Loaded Observatory run']])+
    select('component','Angle source',[['real','Real projection'],['imag','Imaginary projection'],['clock','Recorded clock'],...['A','B','C'].map(k=>[k,'Channel '+k+' phase'])])+
    pair(field('seed','SIMS seed',24,0,399,1),
         field('lag','Lag',1,1,100,1),field('span','Final window',100,1,50000,1))+
    head('Compare steps')+btn('oneLag','One update')+btn('twoLag','Two updates')+
    btn('toAxis','SIMS half-turn ↗')+note('The two projections use the same balanced axis. Gaps mark undefined bearings.'),
  attractors:()=>pair(field('A','A',Math.PI,1.000001,4.999999),field('B','B',Math.E,0,12),
         field('x0','Start x₀',.86,.01,100),field('steps','Iterations',48,1,1000,1))+
    head('Compare basins')+btn('split','Two attractors · π and e')+btn('merge','One attractor')+btn('critical','Neutral slope')+
    btn('unity','Start at unity')+btn('swap','Exchange starting values')+note('Positive x · +Bx² convention. The second orbit begins at 1/x₀.'),
  averaging:()=>pair(field('A','Growth A',.01,.005,.05),field('eta','Depth η',.95,0,.99),
       field('gamma','Speed γ',1,.01,26),field('k0','Initial κ',1,.8,1.3),
       field('phi0','Phase °',0,0,180),field('cutoff','Time cutoff',20,.001,500))+
    head('Reference cases')+btn('slow','Early divergence · trial 29')+btn('fast','Fast transport · γ = 5')+btn('plain','Disable modulation')+
    head('Inspect trace')+btn('stop','Time cutoff')+btn('turn','Next complete circuit')+btn('terminal','Divergence limit')+
    note('Each circuit advances phase by π. Playback uses phase samples. T* marks divergence.')
 }
 function render(view,d,i,mode,p){
   const r=d.rows[i]
   let caption,hint,out,extra
   if(view==='harmonics'){
     const src=p.source==='live'?'Observatory':'Seed '+p.seed
     caption=mode===2?'Reference · 12 samples':src+'  ·  '+p.component+'  ·  '+(i<d.lag?'#'+i:(i-d.lag)+' → '+i)
     hint=['White rings show the previous markers at the selected lag. Filled dots show the current readings.',
        'The white ring marks the prior direction. The amber ring marks its exact opposite. The triangles use the Half-turn reference frame.',
        'The same twelve ticks sample cos(12u) at its peaks and cos(6u) at alternating extremes.'][mode]
     extra='Window medians'
     out=block('Triangle change · m = 3',large(fmt(r[8],9))+row('Sixfold · m = 6',fmt(r[11],8))+row('Rosette · m = 12',fmt(r[14],8))+note('0 = unchanged · 1 = reversed'))+
        block('Final '+d.total+' pairs',row('Valid',d.valid+' / '+d.total)+[1,3,6,12].map((m,k)=>row('Median · m = '+m,fmt(d.med[k],8))).join(''))+
        block('Angle source',row('Bearing',r[1]==null?'Undefined':fmt(r[1]*180/Math.PI,3)+'°')+(p.component==='clock'?row('Ticks per turn',p.ticks):['real','imag'].includes(p.component)?row('Relative length',fmt(r[2],5)):row('Channel',p.component))+
          note(p.source==='live'?'Loaded run · seed '+p.runSeed:'g = 0.6668 · ε = 0.0002'))
   }else if(view==='attractors'){
     caption='Iteration '+i+'  ·  '+(d.roots.length===3?'Split basins':d.roots[0][2]==='neutral'?'Neutral slope':'Single basin')
     hint=mode===0?'Log axes · tap to choose x₀. The dotted diagonal marks fixed points.':'Starting values approach the marked roots. Tap the basin to choose x₀.'
     extra='Fixed points'
     out=block('Paired iterates',large(fmt(r[1],7))+row('Partner',fmt(r[2],7))+row('Product error',fmt(r[5],3))+row('Local slope',fmt(r[7],6)))+
        block('Fixed points · slope',d.roots.map(([x,m,state])=>row(fmt(x,6),fmt(m,5))+note(state)).join(''))+
        block('Original orbit',row('Predicted limit',fmt(d.limit,6))+row('Distance',fmt(r[6],5))+row('Within 10⁻⁶',d.reach<0?'Pending':'#'+d.reach)+note('Both starting values evolve independently.'))
   }else{
     const last=i===d.rows.length-1
     const completed=d.full.filter(c=>c[3]<=i)
     const current=d.cycles.find(c=>c[3]>=i)
     caption='t = '+fmt(r[2],4)+'  ·  '+(last?'Divergence':fmt(r[3],3)+' turns')
     hint=['Petals track the modulation. Bars show time spent in each 15° sector from the start phase. The dashed line marks equal dwell.',
        'One pair per circuit, including the final partial circuit. The vertical marker follows playback.',
        'At equal phase the curves meet after each completed circuit. The final open marker is the limit Y = 0.',
        'The scale follows completed circuits only. Use Circuit averages to include the final partial circuit.'][mode]
     extra='Circuit table'
     out=block('Divergence time T*',large(fmt(d.T,6))+row('Unmodulated T₀',fmt(d.T0,6))+row('At t = '+fmt(p.cutoff,3),d.T>p.cutoff?'Finite':'Diverged')+
        note(fmt(d.turns,5)+' circuits before divergence.'))+
        block('At cursor',row('Elapsed time',fmt(r[2],5))+row('Complete circuits',completed.length)+row('Curvature κ',last?'Diverges':fmt(r[6],5))+row('Transformed Y',fmt(r[5],6)))+
        ((mode===1||mode===3)&&current?block('Circuit '+current[0]+(current[1]?' · full':' · partial'),row('Angle mean',fmt(current[8],7))+row('Time mean',fmt(current[9],7))+row('ΔY',fmt(current[10],6))):'')+
        block('Cumulative means',row('Equal angle',fmt(r[8],6))+row('Equal time',fmt(r[9],6))+row('Y residual',fmt(r[10],4))+
         row('ΔY per full turn',fmt(-d.rate*Math.PI,6))+note('Scalar reference · p = 12/π.'))
   }
   return {caption,hint,out,extra}
 }
 return {presets,render}
}

export const values={
  oneLag:{lag:1},twoLag:{lag:2},split:{A:Math.PI,B:Math.E,x0:.86},merge:{A:2,B:3,x0:.6},
  critical:{A:3,B:4,x0:.6},unity:{x0:1},plain:{eta:0},
  slow:{gamma:.01,k0:1+.1*29/30,phi0:174,A:.01,eta:.95,cutoff:20},
  fast:{gamma:5,k0:1,phi0:0,A:.01,eta:.95,cutoff:20}
}
let replay
export async function compute(p,api,run,id){
  if(p.view==='attractors')return attractors(p)
  if(p.view==='averaging')return phaseStudy(p)
  if(p.source==='sims'){
    if(replay?.params.seed!==p.seed)replay=await api('api/sims',{source:'archive',trace:true,seed:p.seed,eps:.0002,g:.6668})
    p.ticks=replay.params.d24_steps
    return bearings(replay.omega,p,replay.phi_index)
  }
  if(!run)throw Error('Open an Observatory recording first.')
  p.run=id;p.runSeed=run.params.seed;p.ticks=run.params.d24_steps
  const s=run.series
  return bearings(s.t.map((_,j)=>[0,1,2].flatMap(i=>{
    const r=s['mag'+i][j],a=s['arg'+i][j]
    return r==null||a==null?[null,null]:[r*Math.cos(a),r*Math.sin(a)]
  })),p,s.phi_index)
}
