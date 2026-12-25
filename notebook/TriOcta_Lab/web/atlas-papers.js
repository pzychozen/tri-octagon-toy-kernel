// Two stand-alone numerical comparisons of published native-map families.
// The inputs are reconstructed here. No app state, integrator or feedback.
const turning = {eps:1/10, g:1/60, lambda:1/300, k:[.999,1,1.001]}
const alternating = {eps:1/20, g:1/5, k:[1,1.2208964704604097,6.35310346037241]}
const sum = a => a.reduce((s,x)=>s+x,0)
const dot = (a,b) => sum(a.map((x,i)=>x*b[i]))
const sub = (a,b) => a.map((x,i)=>x-b[i])
const add = (a,b,t=1) => a.map((x,i)=>x+t*b[i])
const inf = a => Math.max(...a.map(Math.abs))
const col = (name,x,y,style='line') => ({name,x,y,style})
const fixed = (name,lo,hi,y) => col(name,[lo,hi],[y,y],'dashed')
const positive = x => x>0 ? x : null
const real = x => x.map(r=>[r,0])
const rotate = ([x,y],t) => [x*Math.cos(t)-y*Math.sin(t),y*Math.cos(t)+x*Math.sin(t)]
const mag = z => z.map(([x,y])=>Math.hypot(x,y))
const arg0 = ([x,y]) => (x || y) ? Math.atan2(y,x) : 0
const dist = (z,w) => Math.max(...z.map(([x,y],i)=>Math.hypot(x-w[i][0],y-w[i][1])))

// Paper A / TC, both stages simultaneous. No scaling or time-step factor.
export function nativeStep(z,{eps,g,k,lambda}) {
  const v = z.map(([x,y],i)=>{
    const d = eps*(k[i]-x*x-y*y)
    const u = z[(i+1)%3], w = z[(i+2)%3]
    return [x+d*x+g*((u[0]-x)+(w[0]-x)), y+d*y+g*((u[1]-y)+(w[1]-y))]
  })
  if (lambda===0) return v
  const angles = v.map(arg0)
  return v.map((p,i)=>rotate(p,lambda*sum(angles.map(t=>Math.sin(3*(t-angles[i]))))))
}

function measure(z) {
  const mean = [0,1].map(j=>sum(z.map(p=>p[j]))/3)
  const E = Math.hypot(...z.flatMap(p=>sub(p,mean)))
  const C = z.map((_,i)=>{
    const [x,y]=z[(i+1)%3], [X,Y]=z[(i+2)%3]
    return x*Y-X*y
  })
  const Wx = C[1]-(C[0]+C[2])/2, Wy = Math.sqrt(3)*(C[2]-C[0])/2
  const Gamma=sum(C)
  // G + GM01 + RX. Evaluate all three terms directly for a closure test.
  const I=sum(z.map(([x,y])=>x*x+y*y))
  const reZ=sum(z.map(([x,y])=>x*x-y*y)), imZ=sum(z.map(([x,y])=>2*x*y))
  const axial=8*(Wx*Wx+Wy*Wy)/(3*I*I)
  const hidden=4*Gamma*Gamma/(3*I*I)
  const bilinear=(reZ*reZ+imZ*imZ)/(I*I)
  return {mean,E,C,Wx,Wy,Gamma,I,axial,hidden,bilinear}
}

// Complement of the largest uncovered circular gap. A principal-value
// max-minus-min would incorrectly fail entrances straddling the negative axis.
export function sectorWidth(z) {
  const [a,b,c] = z.map(arg0).sort((x,y)=>x-y)
  return Math.min(c-a, 2*Math.PI-(b-a), 2*Math.PI-(c-b))
}

function hostOf(p) {
  const q = {...p,lambda:0}
  let z = real(p.k.map(Math.sqrt))
  for(let i=0;i<500;i++){
    const next=nativeStep(z,q)
    if(dist(z,next)<1e-15) return next.map(([x])=>x)
    z=next
  }
  throw Error('Host iteration did not settle.')
}

// TC §5 uses j = n - 50. Its full-state bound also bounds the
// maximum magnitude error by the reverse triangle inequality.
function tailBound(j) {
  const c=1-3*Math.SQRT2/200, beta=.8571
  return .2*beta**j + (107701/12800000)*(c**(2*j)-beta**j)/(c*c-beta) + .275*c**j
}

function capture({depth,offset=1,bearing,hand,steps}) {
  const original = depth===2 && offset===1 && bearing===0 && hand==='direct'
  const profile = hostOf(turning)
  const seed = [[1,1],[1,1],[offset,-depth]].map(([x,y])=>
    rotate([x,hand==='mirror'?-y:y],bearing*Math.PI/180))
  const rows=[]
  let z=seed
  for(let n=0;n<=steps;n++){
    const radii=mag(z), width=sectorWidth(z)
    const radial=inf(radii.map(r=>r-1))
    const inside=radial<=.1 && width<=Math.PI/12
    rows.push({n, ...measure(z), radii, width, inside, radial,
      amplitudeError:inf(sub(radii,profile)),
      bound:original && n>=50 ? tailBound(n-50) : null})
    z=nativeStep(z,turning)
  }
  const [p,q,r] = rows.slice(0,3).map(row=>row.mean)
  const [a,b]=sub(q,p),[c,d]=sub(r,q)
  const turn=a*d-b*c
  const entry=rows.find(row=>row.inside)?.n ?? null
  const final=rows.at(-1), check=rows[50], x=rows.map(row=>row.n)
  const series=(name,f)=>col(name,x,rows.map(row=>positive(f(row))))
  const convergence=[
    series('Spread E',r=>r.E), series('Area ‖C‖',r=>Math.hypot(...r.C)),
    series('Amplitude error',r=>r.amplitudeError)
  ]
  if(original) convergence.push({...series('TC upper bound',r=>r.bound), style:'dashed'})
  return {
    metrics:[
      ['Mean turn Kₘ',turn.toFixed(9)],['Inside at 50',check.inside?'Yes':'No'],
      ['Width at 50',(check.width*180/Math.PI).toFixed(3)+'°'],['Final spread E',final.E.toPrecision(5)]
    ],
    plots:[
      {title:'When do both ratios reach 1 or below?', xLabel:'Update n', yLabel:'Ratio to limit', yLog:true,
       series:[series('Radius error / 0.1',r=>r.radial/.1),series('Width / 15°',r=>r.width*12/Math.PI), fixed('Limit',0,steps,1)]},
      {title:'Unequal amplitudes can stay aligned',xLabel:'Update n',yLabel:'Magnitude',yLog:true,series:convergence}
    ],
    notes:[
      original ? 'TC certifies the original entrance inside the domain at update 50. The full-state bound from 50 also bounds amplitude error.'
               : 'This modified entrance is a numerical control. The certificate and its bound apply to the original entrance.',
      (entry===null ? 'No sampled point entered.' : 'First sampled entry at n = '+entry+'.')+' Width uses ordinary angles. Radius error is the largest deviation from 1. Log plots omit zero.',
      ...(original?['Independent local interval checks place first entry at 41 throughout a ±10⁻⁹ box on the six real seed coordinates. The coefficients are fixed.']:[]),
      ...(depth===1 && offset===-1 ? ['Opposite vectors share a line and have zero area. Their 180° separation initially fails the ordinary 15° test.']:[]),
      'Conjugation reverses the turn. The limiting amplitudes in the domain are approximately '+profile.map(x=>x.toFixed(6)).join(', ')+'.'
    ],
    parameters:turning, seed, profile, turn, entry, rows
  }
}

const turnDefaults={depth:2,offset:1,bearing:0,hand:'direct',steps:180}
const turnTool = {
  id:'turning-capture',title:'Turning and capture',
  summary:'Follow a turning triad into the coherent domain. Compare the signed turn with its mirror and look for amplitude spread after the area fades.',
  formula:'Kₘ = Im[conj(m₁ − m₀) (m₂ − m₁)]     0.9 ≤ |Ωᵢ| ≤ 1.1     Δθ ≤ 15°',
  sources:[
    {path:'papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex',label:'TURN',locator:'Mean turn and invariant domain'},
    {path:'papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex',label:'TC',locator:'§§2–5 · finite entry and tail'}
  ],
  controls:[
    {key:'offset',label:'Real part of C',min:-1,max:1,step:.01,value:1},
    {key:'depth',label:'Depth d in C = x − id',min:0,max:2.5,step:.01,value:2},
    {key:'bearing',label:'Common bearing (°)',min:-180,max:180,step:1,value:0},
    {key:'hand',label:'Entrance',options:{direct:'Direct',mirror:'Complex conjugate'},value:'direct'},
    {key:'steps',label:'Updates',min:60,max:400,step:10,value:180}
  ],
  presets:[
    {name:'Original turn',values:{...turnDefaults}},
    {name:'Mirror',values:{...turnDefaults,hand:'mirror'}},
    {name:'Across ±180°',values:{...turnDefaults,bearing:171}},
    {name:'Opposed channel',values:{...turnDefaults,offset:-1,depth:1}}
  ],
  compute:capture
}

// Paper G / ABC §2. Compute the positive host and compressed imaginary
// block rather than inserting a rounded critical coupling.
function branchFrame() {
  const p = alternating, u=hostOf(p)
  const [A,B,C]=u, s=Math.hypot(A,B), r=Math.hypot(...u)
  const V=[[B/s,-A/s,0],[A*C/(s*r),B*C/(s*r),-s/r]]
  const M = v=>v.map((x,i)=>x*(1+p.eps*(p.k[i]-u[i]**2))+p.g*(sum(v)-3*x))
  const a=dot(V[0],M(V[0])), b=dot(V[0],M(V[1])), d=dot(V[1],M(V[1]))
  const m1=(a+d+Math.hypot(a-d,2*b))/2
  const e=[b,m1-a].map(x=>x/Math.hypot(b,m1-a))
  function lift(z) {
    return u.map((x,i)=>[x+z[i],V[0][i]*z[3]+V[1][i]*z[4]])
  }
  function quotient(z) {
    const re=dot(u,z.map(p=>p[0])), im=dot(u,z.map(p=>p[1]))
    if(Math.hypot(re,im)<1e-12) throw Error('Gauge projection is too small.')
    const aligned=z.map(p=>rotate(p,-Math.atan2(im,re)))
    return [...aligned.map((p,i)=>p[0]-u[i]),...V.map(v=>dot(v,aligned.map(p=>p[1])))]
  }
  return {u,V,e,m1,lambdaC:(1+1/m1)/9,sigma:9*m1,lift,quotient}
}

function solve(A,b) {
  const rows=A.map((r,i)=>[...r,b[i]])
  for(let i=0;i<rows.length;i++){
    let j=i
    for(let k=i+1;k<rows.length;k++) if(Math.abs(rows[k][i])>Math.abs(rows[j][i])) j=k
    if(Math.abs(rows[j][i])<1e-12) throw Error('Singular numerical branch correction.')
    const pivot=rows[j]
    rows[j]=rows[i]
    rows[i]=pivot.map(x=>x/pivot[i])
    for(let k=0;k<rows.length;k++) if(k!==i) rows[k]=add(rows[k],rows[i],-rows[k][i])
  }
  return rows.map(r=>r.at(-1))
}

const conjugateSlice = z=>z.map((x,i)=>i<3?x:-x)
const cubic=.0865248497218 // midpoint of ABC §2's published bounds

// A numerical comparison, deliberately distinct from ABC's interval
// construction. Only solve at positive offsets. Reject collapse to the host.
function cycle(frame,mu) {
  const {e,lift,quotient,sigma,lambdaC}=frame
  const p={...alternating,lambda:lambdaC+mu}
  const leading=Math.sqrt(sigma*mu/cubic)
  const residual=z=>sub(quotient(nativeStep(lift(z),p)),conjugateSlice(z))
  let z=[0,0,0,...e.map(x=>leading*x)]
  if(mu>0){
    for(let i=0;i<12;i++){
      const f=residual(z)
      if(inf(f)<2e-14) break
      const h=1e-5
      const cols=z.map((x,j)=>{
        const plus=z.slice(),minus=z.slice()
        plus[j]=x+h
        minus[j]=x-h
        return sub(residual(plus),residual(minus)).map(t=>t/(2*h))
      })
      const J=z.map((_,j)=>cols.map(c=>c[j]))
      z=sub(z,solve(J,f))
    }
  }
  const amplitude=dot(e,z.slice(3)), state=lift(z)
  const defect=inf(residual(z)), next=nativeStep(state,p)
  const closure=dist(nativeStep(next,p),state)
  if(!(defect<1e-11 && closure<1e-10 && (mu===0 || amplitude>.1*leading)))
    throw Error('Could not resolve a nontrivial cycle at this precision.')
  return {mu,leading,amplitude,state,defect,closure,...measure(state)}
}

function branch({mu,entrance,steps,window,readout}) {
  const frame=branchFrame(), {u,m1,sigma,lambdaC,e,quotient}=frame
  const selected=cycle(frame,mu)
  const sweep=Array.from({length:41},(_,i)=>cycle(frame,i/8000))
  const p={...alternating,lambda:lambdaC+mu}
  const sign=entrance==='mirror'?-1:1
  const seed=entrance==='cycle' ? selected.state : entrance==='host' ? real(u)
    : [[1,0],[-.5,-sign*Math.sqrt(3)/2],[-.5,sign*Math.sqrt(3)/2]]
  let z=seed, last
  const rows=[]
  for(let n=0;n<=steps;n++){
    const {Wx,Wy,Gamma,I,axial,hidden,bilinear}=measure(z)
    const amplitude=dot(e,quotient(z).slice(3))
    rows.push({n,Wx,Wy,Gamma,I,axial,hidden,bilinear,amplitude})
    if(n===steps) last=dist(z,nativeStep(nativeStep(z,p),p))
    else z=nativeStep(z,p)
  }
  const labels={Wx:'Wₓ',Wy:'Wᵧ',Gamma:'Γ',amplitude:'a'}
  const current=rows.at(-1)
  const from=window==='tail'?Math.max(0,steps-80):0
  function parity(name,k){
    const part=rows.slice(from).filter(r=>r.n%2===k)
    return col(name,part.map(r=>r.n),part.map(r=>r[readout]),part.length<=50?'both':'line')
  }
  const split=readout==='split'
  const xs=sweep.map(r=>r.mu), abs=split?0:Math.abs(selected[readout])
  const limits=abs===0 ? [fixed('Host',from,steps,0)] :
    [fixed('Upper',from,steps,abs),fixed('Lower',from,steps,-abs)]
  const endpoint=mu===.005&&(entrance==='direct'||entrance==='mirror')
  const timePlot=split?
    {title:'Where is the intensity squared?',xLabel:'Update n',yLabel:'Fraction',yRange:[0,1],
     series:[['Axial W','axial'],['Hidden Γ','hidden'],['Bilinear','bilinear']].map(([name,k])=>
       col(name,rows.slice(from).map(r=>r.n),rows.slice(from).map(r=>r[k])))}:
    {title:'Sign at alternate updates',xLabel:'Update n',yLabel:labels[readout],
     series:[parity('Even',0),parity('Odd',1),...limits]}
  return {
    metrics:[
      ['Critical λ',lambdaC.toFixed(9)],['Fixed λ',p.lambda.toFixed(9)],
      ['Solved amplitude',selected.amplitude.toFixed(6)],['Final two-step error',last.toExponential(2)]
    ],
    plots:[
      timePlot,
      {title:'Branch across fixed offsets',xLabel:'Offset μ',yLabel:'Amplitude |a|',
       series:[col('Solved',xs,sweep.map(r=>r.amplitude)),col('Onset law',xs,sweep.map(r=>r.leading),'dashed'),
         col('Selected',[mu],[selected.amplitude],'scatter'),col('Last sample',[mu],[Math.abs(current.amplitude)],'scatter')]}
    ],
    notes:[
      'Each branch point uses its own fixed λ. The dashed law is a near-onset approximation. The final two-step error is ‖F²(Ωₙ) − Ωₙ‖∞.',
      split ? 'The three terms in I² = 8|W|²/3 + 4Γ²/3 + |Σ Ωᵢ²|² are shown as fractions of I². Squaring hides sign reversals.' :
      (mu===0 ? 'At onset the two parities coincide at the host.' :
        'The levels mark opposite readings on a separately solved cycle. Its two-step closure error is '+selected.closure.toExponential(2)+'.')+
        ' A small error alone also occurs at the fixed host.',
      endpoint ? 'Paper G certifies capture for this Fourier entrance or its mirror. Update 301 suffices. ABC identifies the cycle with the branch.'
               : 'ABC proves connection through μ = 0.005. Attraction is established near onset and on 0.004999–0.005. Intermediate attraction remains open.'
    ],
    parameters:p, seed, frame:{u,m1,sigma,lambdaC,e,cubic}, selected, sweep, rows, last
  }
}

const branchDefaults={mu:.005,entrance:'direct',steps:360,window:'tail',readout:'Wx'}
const branchTool = {
  id:'alternating-branch',title:'Alternating branch',
  summary:'Track the two signs hidden by an average. Compare a Fourier entrance with the alternating cycle and the stationary host at the same offset.',
  formula:'λ = λc + μ     F̂(z) = Hz     a² ≈ 9m₁ μ / c_nf     H(ξ, η) = (ξ, −η)',
  sources:[
    {path:'papers/PAPER_G/v0.1.1/source/paper_g.tex',label:'Paper G',locator:'M2 and repaired M3 · axial signs and capture'},
    {path:'papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex',label:'ABC',locator:'§§2–4 · quotient and onset, endpoint and attraction results'},
    {path:'papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex',label:'GM01',locator:'Sharp native bound · area and intensity'}
  ],
  controls:[
    {key:'mu',label:'Offset μ',min:0,max:.005,step:.000001,value:.005},
    {key:'entrance',label:'Entrance',options:{direct:'Fourier',mirror:'Conjugate Fourier',cycle:'Solved branch',host:'Real host'},value:'direct'},
    {key:'readout',label:'Readout',options:{Wx:'Axial Wₓ',Wy:'Axial Wᵧ',Gamma:'Hidden area Γ',amplitude:'Projection a',split:'Intensity split'},value:'Wx'},
    {key:'steps',label:'Updates',min:80,max:2000,step:10,value:360},
    {key:'window',label:'Time span',options:{tail:'Last 80 updates',all:'Full run'},value:'tail'}
  ],
  presets:[
    {name:'Fourier capture',values:{...branchDefaults}},
    {name:'Mirror',values:{...branchDefaults,entrance:'mirror'}},
    {name:'Intensity split',values:{...branchDefaults,readout:'split',window:'all',steps:80}},
    {name:'Near onset',values:{...branchDefaults,mu:.00005,steps:1000,readout:'amplitude'}},
    {name:'Fixed host',values:{...branchDefaults,entrance:'host'}}
  ],
  compute:branch
}

export const instruments = [turnTool,branchTool]
