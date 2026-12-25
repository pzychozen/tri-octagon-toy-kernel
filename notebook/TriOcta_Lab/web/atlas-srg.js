// Analytical observers. No state, clock or parameters are imported from a run.
const root = 'SRG_REDISCOVERY/PAPERS/'
const u = Math.exp(-10), v = Math.exp(10), eps = 1e-6, f = u - eps
const alpha = 13 / 18, beta = 5 / 18
const h = y => 0.1 * Math.tanh(y)
const signed = q => q === 0 ? 0 : Math.sign(q) * Math.min(v, Math.max(u, Math.abs(q) + eps))

function gridStep(y, gain) {
  const p = y.map((x, i) => y.length === 1 ? x + h(x) : alpha*x + beta*y[1-i] + h(x))
  return p.map(x => signed(gain*x))
}

const targets = {
  single: {label: 'One site', goal: [u], limit: f / (u + h(u))},
  same: {label: 'Equal signs', goal: [u, u], limit: f / (alpha*u + h(u))},
  opposite: {label: 'Opposite signs', goal: [u, -u], limit: f / (4*u/9 + h(u))}
}
const labels = Object.fromEntries(Object.entries(targets).map(([key,t]) => [key,t.label]))
const grid = {
  id: 'signed-grid',
  title: 'Signed grid',
  summary: 'Can a zero site receive its neighbor and reach the compression floor? Compare the exact two-pass threshold with what happens on the next pass.',
  formula: 'Fₘ(Y) = Cₛ(m[TY + 0.1 tanh Y])   ·   u = exp(−10)   ·   f = u − 10⁻⁶',
  sources: [{
    path: root + 'SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex',
    label: 'Signed-grid reachability', locator: '§§2–10 · January stencil, scalar fibers and sharp gains'
  }],
  controls: [
    {key:'target', label:'Floor target', options:labels, value:'same'},
    {key:'gain', label:'Second gain m₂', min:0.01, max:2.2, step:0.001, value:1},
    {key:'perturb', label:'First pass', options:{exact:'Optimal witness', plus:'Add +10⁻¹² f at site 2', minus:'Add −10⁻¹² f at site 2'}, value:'exact'}
  ],
  presets: [
    {name:'Zero receives', values:{target:'same',gain:1,perturb:'exact'}},
    {name:'Break exact zero', values:{target:'same',gain:1,perturb:'plus'}},
    {name:'Opposed pair', values:{target:'opposite',gain:1.6,perturb:'exact'}},
    {name:'Blocked singleton', values:{target:'single',gain:1,perturb:'exact'}}
  ],
  compute({target,gain,perturb}) {
    const {limit,goal} = targets[target]
    // q is a first-pass precompression vector, never a guessed solution for X.
    const q = target === 'single' ? [f/2] : [f/2, target === 'same' ? 0 : -f/2]
    if (q.length === 2) q[1] += ({exact:0,plus:1,minus:-1})[perturb] * 1e-12*f
    const rows = [q.map(signed)]
    // Holding the second gain for passes 3–8 is a separate observer choice.
    while (rows.length < 8) rows.push(gridStep(rows.at(-1), gain))
    const matches = y => y.every((x,i) => x === goal[i])
    const held = matches(gridStep(goal,gain))
    const hit = matches(rows[1])
    const axis = Array.from({length:220},(_,i)=>(i+1)/100)
    const pass = rows.map((_,i)=>i+1)
    const delta = 1-gain/limit
    const zeroNote = target === 'single'
      ? 'Both periodic axes cancel on one site. The site 2 perturbation has no effect here.'
      : target === 'same'
        ? 'The optimal first-pass input to compression is (f/2, 0). Any nonzero perturbation of site 2 within the floor interval gives ±u there. Each neighbor counts twice.'
        : 'Both optimal input magnitudes are f/2. The tiny perturbation stays inside the same compression interval.'
    return {
      metrics: [
        ['Maximum gain',limit.toFixed(8)],
        ['Two-pass access',gain <= limit ? 'Possible' : 'Blocked'],
        ['Trial at pass 2',hit ? 'Hit' : 'Miss'],
        ['Target fixed',held ? 'Yes' : 'No']
      ],
      plots: [
        {title:'Access by target', xLabel:'Second gain m₂', yLabel:'1 − m₂ / limit', series:[
          ...Object.values(targets).map(t=>({name:t.label,x:axis,y:axis.map(m=>1-m/t.limit)})),
          {name:'Threshold',x:[axis[0],axis.at(-1)],y:[0,0],style:'dashed'},
          {name:'Selected',x:[gain],y:[delta],style:'scatter'}
        ]},
        {title:'Trial at fixed gain', xLabel:'Pass', yLabel:'Signed value / u', series:[
          ...goal.map((_,j)=>({name:'Site '+(j+1),x:pass,y:rows.map(y=>y[j]/u),style:'both'})),
          {name:'Floor +u',x:[1,8],y:[1,1],style:'dashed'},
          ...(target==='opposite' || perturb==='minus' && target==='same'
            ? [{name:'Floor −u',x:[1,8],y:[-1,-1],style:'dashed'}] : [])
        ]}
      ],
      notes: [
        'Nonnegative margin means some real precursor exists for every positive first gain. This is an existence test for the selected small grid. It gives no sampling probability.',
        zeroNote,
        'The trial starts at the first compressed field and reuses m₂ through pass 8. That continuation is an experiment outside the historical schedule.'
      ],
      optional: {u,epsilon:eps,firstPrecompression:q,passes:rows,goal,limit,limits:Object.fromEntries(Object.entries(targets).map(([k,t])=>[k,t.limit])),hit,held}
    }
  }
}

const pi = Math.PI
const zeta3 = 1.2020569031595943
const reference = zeta3 / (4*pi**3)
const wave = (k,n) => 2*n*Math.sin(pi*k/n)

// Compute at unit circumference. T_N scales by L³. The unpaired midpoint
// contributes once on an even lattice, whereas the two directions count twice.
function trace(n) {
  const m = Math.floor((n-1)/2), mid = n%2 === 0 ? 1 : 0
  let harmonic = 0, t = mid/(2*n)**3, inverse = mid/(2*n)**2
  for (let k=1;k<=m;k++) {
    const w = wave(k,n)
    harmonic += 1/k
    t += 2/w**3
    inverse += 2/w**2
  }
  const bound = pi**2*harmonic/(64*n*n) + 1/(8*pi**3*m*m) + mid/(8*n**3)
  const finitePart = n/(2*pi*Math.tan(pi/(2*n))) - (n/pi)**2
  return {n,t,inverse,finitePart,error:Math.abs(t-reference),bound}
}

const ring = {
  id:'srg-ring',
  title:'Spectral ring',
  summary:'Follow a periodic lattice toward its continuum trace. Test how long the low modes follow the continuum when both use free-particle evolution.',
  formula:'λₖ = [2N sin(πk/N) / L]²   ·   Tₙ = Σₖ₌₁ᴺ⁻¹ λₖ⁻³ᐟ²   ·   ℏ = m = 1',
  sources:[{
    path:root+'SRG_QUANTUM_RING_SPECTRAL_CORRESPONDENCE/publication/v0.1/SRG_QUANTUM_RING_v0.1.tex',
    label:'SRG quantum ring',locator:'§§2–6 · paired trace, dispersion, finite-band estimate and calibration'
  }],
  controls:[
    {key:'n',label:'Sites N',min:3,max:512,step:1,value:64},
    {key:'length',label:'Circumference L',min:0.25,max:5,step:0.05,value:1},
    {key:'time',label:'Comparison time',min:0,max:1,step:0.001,value:0.02},
    {key:'band',label:'Requested band K',min:1,max:128,step:1,value:10}
  ],
  presets:[
    {name:'Low modes',values:{n:64,length:1,time:0.02,band:10}},
    {name:'Resolve the band',values:{n:256,length:1,time:0.02,band:10}},
    {name:'Odd lattice',values:{n:63,length:1,time:0.1,band:31}},
    {name:'Double the loop',values:{n:64,length:2,time:0.02,band:10}}
  ],
  compute({n,length,time,band}) {
    const K = Math.min(band,Math.floor((n-1)/2))
    const chosen = trace(n)
    const resolution = Array.from({length:510},(_,i)=>i+3)
    const sweep = resolution.map(trace)
    const modes = Array.from({length:K+1},(_,i)=>i)
    const modal = modes.map(k=>{
      const phaseLag = ((2*pi*k)**2 - wave(k,n)**2)*time/(2*length**2)
      return 2*Math.abs(Math.sin(phaseLag/2))
    })
    const maximum = []
    for (const value of modal) maximum.push(Math.max(value,maximum.at(-1) ?? 0))
    const bound = modes.map(k=>2*pi**4*k**4*time/(3*length**2*n**2))
    const calibration = 4*pi**2/(Math.E*(1+Math.sqrt(5))/2)
    const actual = chosen.t*length**3
    return {
      metrics:[
        ['Trace Tₙ',actual.toPrecision(6)],
        ['Continuum',(reference*length**3).toPrecision(6)],
        ['Calibrated γₙ',(calibration*chosen.t).toFixed(7)],
        ['Band error',maximum.at(-1).toPrecision(4)]
      ],
      plots:[
        {title:'Trace convergence',xLabel:'Sites N',yLabel:'Absolute error / L³',xLog:true,yLog:true,series:[
          {name:'Measured',x:resolution,y:sweep.map(q=>q.error)},
          {name:'Upper bound',x:resolution,y:sweep.map(q=>q.bound),style:'dashed'},
          {name:'Selected',x:[n],y:[chosen.error],style:'scatter'}
        ]},
        {title:'Evolution across the band',xLabel:'Mode k',yLabel:'Phase chord',series:[
          {name:'Mode',x:modes,y:modal,style:'both'},
          {name:'Worst so far',x:modes,y:maximum},
          {name:'Bound ≤ 2',x:modes,y:bound.map(b=>Math.min(2,b)),style:'dashed'}
        ]}
      ],
      notes:[
        'The trace omits the constant mode. Each ±k pair counts twice.'+(n%2===0 ? ' The midpoint counts once.' : ' This odd lattice has no midpoint.'),
        'The chart uses K = '+K+' to keep N > 2K. Its envelope is the largest phase chord over |k| ≤ K. The analytic bound is capped at the diameter of the unit circle.',
        'The comparison adopts free-particle dynamics. Multiplying Tₙ / L³ by 4π²/(eφ) calibrates γₙ toward '+(calibration*reference).toFixed(7)+'. Neither assumption changes the SRG recursion.'
      ],
      optional:{bandUsed:K,uncappedBandBounds:bound,trace:actual,limit:reference*length**3,traceErrorBound:chosen.bound*length**3,
        inverseTrace:chosen.inverse*length**2,bulkSubtracted:chosen.finitePart,calibration,gammaReference:calibration*reference}
    }
  }
}

const squared = ([x,y]) => x*x+y*y
const sum = a => a.reduce((s,q)=>s+q,0)
function spread(z) {
  // The three edges of C3 count each unordered pair once.
  return sum(z.map(([x,y],i)=>{
    const [X,Y]=z[(i+1)%3]
    return (x-X)**2 + (y-Y)**2
  }))
}

const budget = {
  id:'intensity-budget',
  title:'Intensity budget',
  summary:'Where does growth come from when graph coupling opposes the state? Separate the first-order terms from the squared increment of a single update.',
  formula:'ΔI = 2ε Σᵢ sᵢ(1−sᵢ) − 2g Σᵢ<ⱼ |ωᵢ−ωⱼ|² + ‖D‖²   ·   sᵢ = |ωᵢ|²',
  sources:[
    {path:'kernel_physics/z_diagnostics.py',label:'Paper E diagnostics',locator:'intensity_budget and potential'},
    {path:'kernel_physics/dynamics.py',label:'Paper A triad',locator:'L3 and _advance · before phase synchronization'}
  ],
  controls:[
    {key:'r',label:'Common radius',min:0,max:2.5,step:0.01,value:1},
    {key:'angle',label:'Phase offset (°)',min:0,max:180,step:1,value:120},
    {key:'g',label:'Graph gain g',min:0,max:1,step:0.0001,value:0.6668},
    {key:'eps',label:'Onsite ε',min:0,max:1,step:0.001,value:0}
  ],
  presets:[
    {name:'Near half-turn',values:{r:1,angle:120,g:0.6668,eps:0}},
    {name:'Balanced overshoot',values:{r:2,angle:0,g:0.2,eps:1}},
    {name:'Mixed drive',values:{r:0.7,angle:52,g:0.4,eps:0.6}},
    {name:'Stationary',values:{r:1,angle:0,g:0.2,eps:0.5}}
  ],
  compute({r,angle,g,eps}) {
    const omega = [0,angle,-angle].map(a=>[r*Math.cos(a*pi/180),r*Math.sin(a*pi/180)])
    const d = omega.map((p,i)=>p.map((q,j)=>
      eps*(1-squared(p))*q + g*(omega[(i+1)%3][j]+omega[(i+2)%3][j]-2*q)))
    const at = a => omega.map((p,i)=>p.map((q,j)=>q+a*d[i][j]))
    const intensity = z => sum(z.map(squared))
    const potential = z => eps*sum(z.map(squared).map(s=>s*s/4-s/2)) + g*spread(z)/2
    const onsite = 2*eps*sum(omega.map(squared).map(s=>s*(1-s)))
    const graph = -2*g*spread(omega)
    const remainder = intensity(d)
    const before = intensity(omega), after = intensity(at(1))
    const initialV = potential(omega), finalV = potential(at(1))
    const delta = after-before, linear = onsite+graph
    const residual = delta-linear-remainder
    const a = Array.from({length:126},(_,i)=>i/100)
    const fmt = x => String(+x.toPrecision(6))
    return {
      metrics:[
        ['First order',fmt(linear)],
        ['Squared step',fmt(remainder)],
        ['Intensity ΔI',fmt(delta)],
        ['Potential ΔV',fmt(finalV-initialV)]
      ],
      plots:[
        {title:'Intensity along the increment',xLabel:'Fraction a',yLabel:'Change in I',series:[
          {name:'Full change',x:a,y:a.map(s=>intensity(at(s))-before)},
          {name:'First order',x:a,y:a.map(s=>s*linear),style:'dashed'},
          {name:'Squared step',x:a,y:a.map(s=>s*s*remainder),style:'dashed'},
          {name:'Unit step',x:[1],y:[delta],style:'scatter'}
        ]},
        {title:'Potential along the increment',xLabel:'Fraction a',yLabel:'Change in V',series:[
          {name:'Full change',x:a,y:a.map(s=>potential(at(s))-initialV)},
          {name:'Tangent',x:a,y:a.map(s=>-s*remainder),style:'dashed'},
          {name:'Unit step',x:[1],y:[finalV-initialV],style:'scatter'}
        ]}
      ],
      notes:[
        'A test triad of radius '+fmt(r)+' has phases 0°, +θ and −θ with all three kᵢ = 1. The first-order change splits into onsite '+fmt(onsite)+' and graph '+fmt(graph)+'.',
        'Only a = 1 is the full amplitude step. The path ω + aD samples one fixed direction D = −∇V. At that step I goes from '+fmt(before)+' to '+fmt(after)+' and V from '+fmt(initialV)+' to '+fmt(finalV)+'.',
        'Phase synchronization preserves intensity but can change the graph potential. These readouts stop before that stage. Neither I nor V has physical energy units.'
      ],
      optional:{omega,increment:d,preSync:at(1),before,after,initialV,finalV,onsite,graph,remainder,delta,residual}
    }
  }
}

export const instruments = [grid,ring,budget]
