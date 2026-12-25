// Three independent readings of the desktop papers. No live kernel or app state.
const samples = (n, f) => Array.from({length:n}, (_,i) => f(i))
const marker = (x, values) => ({
  name:'Selected', x:values.map(()=>x), y:values, style:'scatter', color:'#ff91ba'
})

// Native Response Geometry §10. Substitute δ = uτ⁴ and ξ = τ⁴w BEFORE
// evaluating the characteristic polynomial. At τ=.001 the eigenvalues
// are of order 1e-12, and a determinant of the raw block loses precision.
function sixBlock(tau, u) {
  const t2 = tau*tau, t4 = t2*t2
  const T = -1.5*u
  const B = -3*u*(8 + u*(10*t4 + t2 - 3))/16
  const D = u*u*(4*t4*u + 3)*(9 - t2)/16
  const p = B - T*T/3, q = -2*T**3/27 + T*B/3 - D
  const disc = -4*p**3 - 27*q*q
  // The u=0 case follows from the explicit nonzero rank-one matrix.
  if (u === 0) return {T,B,D,disc,real:[0,0,0],imag:[0,0,0],kind:'Defective'}
  if (disc >= 0) {
    const r = 2*Math.sqrt(-p/3)
    const phase = Math.acos(Math.max(-1,Math.min(1,-4*q/r**3)))/3
    const real = samples(3,j => T/3 + r*Math.cos(phase - 2*j*Math.PI/3))
    return {T,B,D,disc,real,imag:[0,0,0],kind:disc>0?'Three real':'Repeated'}
  }
  // On this interval q<0. The dominant cube root is positive.
  const a = Math.cbrt(-q/2 + Math.sqrt(-disc/108)), b = -p/(3*a)
  const h = Math.sqrt(3)*(a-b)/2
  const re = T/3 - (a+b)/2
  return {T,B,D,disc,real:[T/3+a+b,re,re],imag:[0,h,-h],kind:'Complex pair'}
}

const response = {
  id:'six-ring-response',
  title:'Six-ring response',
  summary:'Follow three phase multipliers as synchronization changes. Can the same six-site ring cross from complex roots to real roots and back again?',
  formula:'r = (1 − τ, 1, 1 + τ)   ·   g = (1 − τ²)/4   ·   3λ = 1 + uτ⁴   ·   w = ξ/τ⁴',
  sources:[
    {path:'Desktop/2/Native_Response_Geometry_v0.1-1.pdf',label:'Native response geometry',locator:'§§7–10 · Theorem 10.1 and its cubic coefficients'},
    {path:'Desktop/2/Native_Response_Geometry_v0.1_supplement(1).zip',label:'Response supplement',locator:'provenance/THEOREM_LEDGER.md · L25–L27'}
  ],
  controls:[
    {key:'tau',label:'Radius offset τ',min:.001,max:.05,step:.001,value:.001},
    {key:'u',label:'Scaled detuning u',min:-1,max:1,step:.001,value:0}
  ],
  presets:[
    {name:'Complex pair',values:{tau:.001,u:-.25}},
    {name:'Square zero',values:{tau:.001,u:0}},
    {name:'Real split',values:{tau:.001,u:.5}},
    {name:'Pair returns',values:{tau:.001,u:1}}
  ],
  compute({tau,u}) {
    const g = (1-tau*tau)/4, eps = 1/20, detuning = u*tau**4
    const radii = [1-tau,1,1+tau]
    const wells = radii.map(r => r*r - g/eps*(3-3*r)/r)
    const here = sixBlock(tau,u)
    // Additional numerical check of the second positive sign change.
    let lo=.5, hi=1
    for (let k=0; k<48; ++k) {
      const mid = (lo+hi)/2
      if (sixBlock(tau,mid).disc>0) lo=mid
      else hi=mid
    }
    const threshold = (lo+hi)/2
    const sweep = samples(401,i => (i-200)/200).concat(threshold).sort((a,b)=>a-b)
    const trace = sweep.map(x=>sixBlock(tau,x))
    const plot = (title,yLabel,key) => ({
      title, yLabel, xLabel:'Scaled detuning u',
      series:[
        ...samples(3, j => ({
          name:'Root '+(j+1),x:sweep, y:trace.map(block=>block[key][j]),
          style:j===2?'dashed':'line'
        })),
        marker(u, [...new Set(here[key])])
      ]
    })
    return {
      metrics:[
        ['Antiperiodic block',here.kind],
        ['Offset 3λ − 1',detuning.toExponential(3)],
        ['Scaled discriminant',here.disc.toExponential(3)],
        ['Second crossing u',threshold.toFixed(6)]
      ],
      plots:[
        plot('Real parts of the roots','Re ξ / τ⁴','real'),
        plot('Imaginary parts','Im ξ / τ⁴','imag')
      ],
      notes:[
        'The two cells have opposite perturbations. At u = 0 the linear response has rank one. Applying it twice gives zero for every input, even though the first response can be nonzero.',
        'The paper proves the local split at zero. Extending the scan locates another discriminant sign change near u = '+threshold.toFixed(6)+'. Coincident curves share a component. The plots use scaled roots to resolve tiny offsets.',
        'This is one phase block of a constructed six-site fixed state with ε = 0.05. A complex pair rules out a positive-definite symmetrizing metric. It alone says nothing about growth or the live three-channel run.'
      ],
      optional:{
        radii,wells,g,eps,detuning,threshold,
        atZeroMatrix:[1,-1,1].map(x=>[1+tau,2,1-tau].map(y=>x*y*tau*tau/4)),
        scaled:here, roots:here.real.map((re,i)=>[re*tau**4,here.imag[i]*tau**4])
      }
    }
  }
}

// For A=B=λ>0 and x>0, factor out x−1 before solving in s=x+1/x ≥ 2.
// Fixed: s²+(1−λ)s−1 = 0. Reciprocal: (s+1)(λs−1) = 0.
function shell(lambda) {
  if (lambda >= .5 && lambda <= 2.5) return {kind:'Hinge only',s:2,r:1,depth:0}
  const reciprocal = lambda<.5
  const s = reciprocal ? 1/lambda : (lambda-1 + Math.hypot(lambda-1,2))/2
  const r = (s+Math.sqrt((s-2)*(s+2)))/2
  return {kind:reciprocal?'Two-cycle':'Fixed pair',s,r,depth:Math.log2(r)}
}
const locks = {
  id:'reciprocal-shells',
  title:'Reciprocal shells',
  summary:'At one setting, two radii trade places on every step. At another, each keeps its own place. Use an SRG contribution pair to start the two paths.',
  formula:'f(x) = (λx⁴ + λx² + 1)/(x⁴ + λx² + λ)   ·   s = x + 1/x ≥ 2   ·   t = s² − 2',
  sources:[
    {path:'Desktop/3/Reciprocal_Rational_Maps__Self_Dual_Hinges__and_Toroidal_Phase_Lifts.pdf',label:'Reciprocal rational maps',locator:'§§4–8 and Appendix B · diagonal locks with a corrected threshold'},
    {path:'Desktop/3/Chirality_Uniqueness_Alpha_Projector.pdf',label:'Chirality and the hinge',locator:'§§2–5 · folded coordinate and λ = 12'},
    {path:'Desktop/1/SRG_CONTRIBUTION_GEOMETRY_v0.1.pdf',label:'Contribution geometry',locator:'§§1–4 · adjacent raw pair and its 51 integer carries'},
    {path:'Desktop/1/SRG_MULTIPLICATION_MASS_SHELL_v0.1-1.pdf',label:'Multiplication geometry',locator:'§§3–4 · positive-pair coordinates'}
  ],
  controls:[
    {key:'lambda',label:'Diagonal A = B = λ',min:.1,max:14,step:.01,value:.4},
    {key:'start',label:'Starting pair',options:{layers:'SRG layers 2 and 3',lock:'Exact shell pair',hinge:'Balanced hinge'},value:'layers'},
    {key:'carry',label:'SRG integer carry q',min:0,max:50,step:1,value:0},
    {key:'steps',label:'Map steps',min:20,max:160,step:10,value:40}
  ],
  presets:[
    {name:'Alternating',values:{lambda:.4,start:'layers',carry:0,steps:40}},
    {name:'2 ↔ ½',values:{lambda:.4,start:'lock',carry:0,steps:20}},
    {name:'Hinge only',values:{lambda:1.8,start:'layers',carry:50,steps:40}},
    {name:'Fixed pair',values:{lambda:12,start:'layers',carry:1,steps:40}}
  ],
  compute({lambda,start,carry,steps}) {
    const {kind,s,r,depth} = shell(lambda)
    const f = x => (lambda*x**4+lambda*x*x+1)/(x**4+lambda*x*x+lambda)
    const a = (48+carry)/100, b = (508-10*carry)/1000, height=Math.sqrt(a*b)
    // New observer convention. The two x coordinates are dimensionless.
    // Iterate independently so the product residual isn't forced to vanish.
    const x0 = start==='layers' ? a/height : start==='lock' ? r : 1
    const y0 = start==='layers' ? b/height : 1/x0
    const path = x => {
      const result = [x]
      for (let n=0;n<steps;++n) result.push(f(result.at(-1)))
      return result
    }
    const X = path(x0), Y = path(y0)
    const defect = Math.max(...X.map((x,i)=>Math.abs(x*Y[i]-1)))
    const axis = samples(steps+1,i=>i)
    const left = samples(81,i=>.1+i/200), right=samples(231,i=>2.5+i/20)
    const branch = (name,x) => ({name,x,y:x.map(l=>shell(l).depth)})
    const stability = 4*(lambda-1)/(2*lambda+1)
    const startNote = start==='layers'
      ? 'The carry gives a = '+a.toFixed(3)+' and b = '+b.toFixed(3)+'. It preserves a + b = 0.988. Starting the map at a/√(ab) and b/√(ab) is a new comparison. The arithmetic layers themselves are static.'
      : 'The carry slider only applies to the SRG start. The exact shell option uses x = 1 when the hinge is the only lock.'
    return {
      metrics:[
        ['Positive locks',kind],
        ['Larger radius',r.toFixed(6)],
        ['Folded t',(s*s-2).toFixed(6)],
        ['Max |xy − 1|',defect.toExponential(2)]
      ],
      plots:[
        {title:'Distance from the hinge',xLabel:'Diagonal λ',yLabel:'log₂ larger radius',xLog:true,series:[
          branch('Two-cycle',left),branch('Fixed pair',right),
          {name:'Hinge',x:[.1,14],y:[0,0],style:'dashed'},
          marker(lambda,[depth])
        ]},
        {title:'Two independent iterates',xLabel:'Step',yLabel:'Signed log₂ radius',series:[
          {name:'First',x:axis,y:X.map(Math.log2),style:'both'},
          {name:'Second',x:axis,y:Y.map(Math.log2),style:'both'}
        ]}
      ],
      notes:[
        'The reciprocal equation gives s = 1/λ. It admits a separate positive pair for 0 < λ < ½, correcting the all-positive exclusion in Theorem 2. The fixed pair appears above 5/2.',
        startNote,
        'The hinge has derivative '+stability.toFixed(5)+'. A discrete orbit can cross sides without sampling x = 1. Radius alone supplies no sign for the kernel’s complex chirality.'
      ],
      optional:{s,folded:s*s-2,r,partner:1/r,kind,hingeSlope:stability,defect,
        carriedPair:start==='layers'?{a,b,height}:null,X,Y}
    }
  }
}

// Memory in Motion §4. Odd cosine projection of the prepared RX solution,
// with unit coefficients, actual finite triangular profiles and no native jumps.
const radius = Math.sqrt(7)/2*(Math.sqrt(3)/12+Math.sqrt(6)/4)/(1+Math.sqrt(3)/2)
const circuit = 2*Math.PI*radius, nu = Math.PI/circuit
const theta = Math.atan(2/Math.sqrt(3)), k = Math.sqrt(8/7)

function green(j) {
  // Composite Simpson rule, with a node on the join between the two cubics.
  const h = j*Math.PI/32, omega = j*nu, sinc = Math.sin(h/2)/(h/2)
  const n = 2048
  let sum = 0
  for (let i=1;i<2*n;++i) {
    const x = i/n, F = x<=1 ? 2/3-x*x+x*x*x/2 : (2-x)**3/6
    sum += (i%2 ? 4 : 2)*F*Math.sin(h*x)
  }
  return (sum/(3*n) + Math.sin(j*theta)*sinc**4/2)/omega
}

function prepare(a, count) {
  const modes = samples(count,i=>2*i+1), S = modes.map(green)
  const N = 256, b0 = 1/S[0]-1
  const cosines = modes.map(j=>samples(N,i=>Math.cos(2*Math.PI*j*i/N)))
  const dot = (xs,ys) => xs.reduce((v,x,i)=>v+x*ys[i],0)
  let coeff = modes.map(j=>j===1?a:0), b, change, passes=0
  do {
    const nonlinearity = samples(N,i=>{
      const z = coeff.reduce((v,c,m)=>v+c*cosines[m][i],0)
      return Math.sinh(k*z)/k-z
    })
    const projection = cosines.map(c=>2*dot(c,nonlinearity)/N)
    b = b0/(1+projection[0]/a)
    const next = S.map((s,i)=>i===0?a:b*s*projection[i]/(1-(1+b)*s))
    change = Math.max(...next.map((x,i)=>Math.abs(x-coeff[i])))
    coeff = next
    ++passes
  } while (change>1e-16*a && passes<20)
  const Z = samples(N,i=>coeff.reduce((v,c,m)=>v+c*cosines[m][i],0))
  const Y = samples(N,i=>coeff.reduce((v,c,m)=>v-c*modes[m]*nu*Math.sin(2*Math.PI*modes[m]*i/N),0))
  // Score the truncated solution against additional modes, including the
  // first omitted mode. An in-basis residual alone can hide a poor truncation.
  const rhs = Z.map(z=>z + b*Math.sinh(k*z)/k)
  const residuals = samples(count+4,i=>{
    const j=2*i+1
    const cs=cosines[i]??samples(N,n=>Math.cos(2*Math.PI*n*j/N))
    return (coeff[i]??0) - (S[i]??green(j))*2*dot(cs,rhs)/N
  })
  return {D:2*b/(k*k),S,modes,coeff,passes,change,residuals,Z,Y}
}

function returnDistance(values) {
  const n = values.length, scale = values.reduce((s,x)=>s+x*x,0)
  return samples(n+1,shift=>{
    let sum=0
    for (let i=0;i<n;++i) sum+=(values[(i+shift)%n]-values[i])**2
    return Math.sqrt(sum/scale)
  })
}

const periods = {
  id:'signed-periods',
  title:'Signed periods',
  summary:'Reconstruct a prepared periodic exchange from its finite-width contacts. Compare the signed receiver coordinate with the stock that loses its sign.',
  formula:'T = L/c   ·   Z(t) = Σⱼ aⱼ cos(jπt/T), j odd   ·   Y = dZ/dt   ·   Hᵣ = Z²/2',
  sources:[
    {path:'Desktop/4/Memory_in_Motion_v0.1.pdf',label:'Memory in Motion',locator:'§§2, 4–6 · prepared family, return obstruction and replays'},
    {path:'Desktop/4/Memory_in_Motion_v0.1_Research/trioctagon-memory-in-motion/research/NEW_RESULTS.md',label:'Investigation 06',locator:'§§1–5 · invariant leaf and empty launches'}
  ],
  controls:[
    {key:'a',label:'First harmonic a',min:.01,max:.4,step:.01,value:.4},
    {key:'terms',label:'Odd harmonics',options:{'1':'1 · leading only','2':'2 · through j = 3','4':'4 · through j = 7','8':'8 · through j = 15'},value:'8'},
    {key:'lag',label:'Shift in circuits',min:0,max:2,step:.0625,value:1}
  ],
  presets:[
    {name:'One circuit',values:{a:.4,terms:'8',lag:1}},
    {name:'Signed return',values:{a:.4,terms:'8',lag:2}},
    {name:'Zero crossing',values:{a:.4,terms:'8',lag:.5}},
    {name:'Leading only',values:{a:.4,terms:'1',lag:1}}
  ],
  compute({a,terms,lag}) {
    const solution=prepare(a,Number(terms))
    const {Z,Y,D,residuals}=solution
    const H=Z.map(z=>z*z/2), n=Z.length, axis=samples(n+1,i=>2*i/n)
    const dz=returnDistance(Z), dh=returnDistance(H)
    const i=Math.round(lag*n/2)
    const residual=Math.max(...residuals.map(Math.abs))
    return {
      metrics:[
        ['Selected D',D.toFixed(9)],
        ['Signed distance',dz[i].toFixed(6)],
        ['Stock distance',dh[i].toFixed(6)],
        ['Harmonic residual',residual.toExponential(2)]
      ],
      plots:[
        {title:'Signed receiver and velocity',xLabel:'Time t / T',yLabel:'Model units',series:[
          {name:'Z',x:axis,y:[...Z,Z[0]]},
          {name:'Y',x:axis,y:[...Y,Y[0]]},
          marker(lag,[Z[i%n],Y[i%n]])
        ]},
        {title:'How long until a return?',xLabel:'Shift / T',yLabel:'Relative RMS distance',series:[
          {name:'Signed Z',x:axis,y:dz},
          {name:'Stock Z²/2',x:axis,y:dh},
          marker(lag,[dz[i],dh[i]])
        ]}
      ],
      notes:[
        'The full signed period is 2T ≈ '+(2*circuit).toFixed(6)+' in model units. At T/2 and 3T/2 the receiver passes through zero with opposite velocities. Its stock repeats every T.',
        'Each distance compares a full trace with its shifted copy and divides by the trace RMS. The harmonic residual checks retained modes and four omitted odd modes. Try the leading term alone.',
        'The odd harmonics impose sign reversal after one circuit. This calculation approximates the prepared exchange family for unit coefficients. It tests neither recurrence from an empty carrier nor continuum stability.'
      ],
      optional:{radius,circuit,nu,k,theta,...solution,H,lagIndex:i,signedDistance:dz[i],stockDistance:dh[i]}
    }
  }
}

export const instruments = [response,locks,periods]
