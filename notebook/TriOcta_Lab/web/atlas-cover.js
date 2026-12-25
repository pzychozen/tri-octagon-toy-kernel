// Paper A. This module works entirely on locally prepared sample states.
import { nativeStep } from './atlas-papers.js'

const idx = Array.from({length:12},(_,j)=>j)
const repeat = triad => idx.map(j=>triad[j%3].slice())
const scaled = [1,1.2208964704604097,6.35310346037241]
const norm = z => Math.hypot(...z.flat())
const diff = (z,w) => z.map(([x,y],j)=>[x-w[j][0],y-w[j][1]])
const fmt = x=>String(+x.toPrecision(5))
// Lookup keeps the zero and repeated entries of special waves exact.
const s = Math.sqrt(3)/2
const cos = [1,s,.5,0,-.5,-s,-1,-s,-.5,0,.5,s]
const wave = k => {
  const c = idx.map(j=>cos[j*k%12])
  return c.map(x=>x/Math.hypot(...c))
}

export function ringStep(z,{eps,k,g,lambda}) {
  const v = z.map(([x,y],j)=>{
    const prev=z[(j+11)%12], next=z[(j+1)%12]
    const onsite=eps*(k[j%3]-x*x-y*y)
    return [x+onsite*x+g*((prev[0]-x)+(next[0]-x)),y+onsite*y+g*((prev[1]-y)+(next[1]-y))]
  })
  if (lambda===0) return v
  const phase = v.map(([x,y])=>x===0&&y===0 ? 0 : Math.atan2(y,x))
  return v.map(([x,y],j)=>{
    const turn=lambda*(Math.sin(3*(phase[(j+11)%12]-phase[j]))+Math.sin(3*(phase[(j+1)%12]-phase[j])))
    return [x*Math.cos(turn)-y*Math.sin(turn),x*Math.sin(turn)+y*Math.cos(turn)]
  })
}

// Unitary Fourier magnitudes. Complex input can give unequal opposite bins.
export function spectrum(z) {
  return idx.map(k=>{
    let re=0, im=0
    z.forEach(([x,y],j)=>{
      const c=cos[j*k%12], b=cos[(j*k+9)%12]
      re+=x*c+y*b
      im+=y*c-x*b
    })
    return Math.hypot(re,im)/Math.sqrt(12)
  })
}

// Project with real deck operators rather than reusing the Fourier sum.
export function deck(z) {
  const p = z.map((q,j)=>q.map((x,t)=>(x+z[(j+3)%12][t]+z[(j+6)%12][t]+z[(j+9)%12][t])/4))
  const e2 = z.map((q,j)=>q.map((x,t)=>(x-z[(j+3)%12][t]+z[(j+6)%12][t]-z[(j+9)%12][t])/4))
  const off = diff(z,p)
  return {u0:norm(p),u2:norm(e2),u13:norm(diff(off,e2)),normal:norm(off)}
}

// Real derivative only on a positive, in-phase reference. A Cartesian
// imaginary perturbation must first be converted to an angle using v_i.
export function linearStep(d,base,next,axis,{eps,k,g,lambda}) {
  const lap=(x,j)=>(x[(j+11)%12]-x[j])+(x[(j+1)%12]-x[j])
  const u = d.map((x,j)=>{
    const r=base[j%3][0]
    return (1+eps*(k[j%3]-(axis==='real'?3:1)*r*r))*x + g*lap(d,j)
  })
  if (axis==='real') return u
  const angle=u.map((x,j)=>x/next[j%3][0])
  return u.map((x,j)=>x+3*lambda*next[j%3][0]*lap(angle,j))
}

const stable={base:'scaled',axis:'imag',mode:'1',delta:0.00001,g:0.2,lambda:0.001,steps:90}
const instrument = {
  id:'cycle-cover',
  title:'Cycle cover',
  summary:'Repeat a triad four times, disturb a single cosine mode and let all twelve sites evolve. Compare departure from the repeated pattern with the linear prediction.',
  formula:'F₁₂(Pω) = P F₃(ω)   ·   V₃ = span{e₀, e₄, e₈}   ·   d⊥ = ‖(I − PP*/4)z‖',
  sources:[
    {path:'papers/PAPER_A/publication/paper_A_publication.md',label:'Paper A',locator:'§§4–8 · deck sectors, exact lift and perturbations'},
    {path:'research/mathematical_atlas/supplements/supplement_a_general_cycle_pullback/TRIOCTAGON_LANE1_SUPPLEMENT_A_GENERAL_CYCLE_PULLBACK_SOURCE_PACKET_v0.1.md',label:'Atlas supplement A',locator:'§§8–14 · image, exception and normalization'},
    {path:'papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md',label:'Coefficient history',locator:'Historical scaled triple'},
    {path:'kernel_physics/dynamics.py',label:'Dynamics',locator:'arg0, phase_sync, step_ring'}
  ],
  controls:[
    {key:'base',label:'Coefficients k',options:{scaled:'Historical scaled',unit:'All ones'},value:'scaled'},
    {key:'axis',label:'Perturbation',options:{imag:'Imaginary · phase',real:'Real · radial'},value:'imag'},
    {key:'mode',label:'Cosine mode',options:{'1':'1 · odd','2':'2 · alternating','3':'3 · odd','4':'4 · repeated','5':'5 · odd','6':'6 · alternating',mixed:'1 + 0.001 × 6'},value:'1'},
    {key:'delta',label:'Initial norm δ',min:0,max:0.02,step:0.00001,value:0.00001},
    {key:'g',label:'Graph gain g',min:0,max:0.3,step:0.001,value:0.2},
    {key:'lambda',label:'Phase strength λ',min:0,max:0.55,step:0.001,value:0.001},
    {key:'steps',label:'Updates',min:1,max:120,step:1,value:90}
  ],
  presets:[
    {name:'Stable branch',values:{...stable}},
    {name:'Growing mode 6',values:{...stable,g:0.3,lambda:0.5,mode:'6',steps:110}},
    {name:'Decaying mode 1',values:{...stable,g:0.3,lambda:0.5,mode:'1',steps:110}},
    {name:'Within the triad',values:{...stable,mode:'4',delta:0.01,steps:20}},
    {name:'Alternating sheets',values:{...stable,mode:'2',delta:0.001,steps:30}},
    {name:'Exact repeat',values:{...stable,delta:0}},
    {name:'Break symmetry',values:{...stable,g:0.3,lambda:0.5,mode:'mixed',steps:110}}
  ],
  compute({base,axis,mode,delta,g,lambda,steps}) {
    const config={eps:0.05,k:base==='unit'?[1,1,1]:scaled.slice(),g,lambda}
    let triad=config.k.map(x=>[Math.sqrt(x),0])
    // Prepare a positive branch independently of the 12-site test.
    for(let t=0;t<256;t++) triad=nativeStep(triad,config)
    const ref=repeat(triad)
    const fixedResidual=norm(diff(nativeStep(triad,config),triad))
    let control=repeat(triad)
    const mixed=mode==='mixed'
    mode=mixed?1:Number(mode)
    const alternate=wave(6)
    const dir=wave(mode).map((x,j)=>mixed?x+0.001*alternate[j]:x)
    let tangent=dir.map(x=>delta*x/Math.hypot(...dir))
    let z=ref.map(([x],j)=>axis==='real'?[x+tangent[j],0]:[x,tangent[j]])
    const initial=spectrum(z)
    const history=[]
    let worstControl=0
    for(let t=0;t<=steps;t++) {
      const error=norm(diff(control,repeat(triad)))
      worstControl=Math.max(worstControl,error)
      const halfShiftError=norm(z.map(([x,y],j)=>[x-z[(j+6)%12][0],y+z[(j+6)%12][1]]))
      history.push({t,...deck(z),separation:norm(diff(z,control)),prediction:Math.hypot(...tangent),control:error,halfShiftError})
      if(t===steps) break
      const next=nativeStep(triad,config)
      tangent=linearStep(tangent,triad,next,axis,config)
      triad=next
      control=ringStep(control,config)
      z=ringStep(z,config)
    }
    const last=history.at(-1)
    const final=spectrum(z)
    const block=mixed?'U₁₃ + U₂':mode===4?'U₀':mode%2===0?'U₂':'U₁₃'
    const x=history.map(row=>row.t)
    const floor=1e-13
    const visible=value=>value>=floor ? value : null
    const curves=[
      {name:'Trial distance',x,y:history.map(row=>visible(row.separation))},
      ...[['U₂','u2'],['U₁₃','u13']].map(([name,key])=>{
        const samples=history.filter(row=>row.t%5===0||row.t===steps)
        return {name,x:samples.map(row=>row.t),y:samples.map(row=>visible(row[key])),style:'scatter'}
      }),
      {name:'Linearized',x,y:history.map(row=>row.prediction>norm(ref)?null:visible(row.prediction)),style:'dashed'}
    ]
    // Exactly repeated controls have zero distance. Show it on a linear axis.
    const zero=delta===0
    return {
      metrics:[
        ['Mode family',block],
        ['Final d⊥',last.normal<floor?'< 10⁻¹³':fmt(last.normal)],
        ['Trial distance',fmt(last.separation)],
        ['Lift error',fmt(worstControl)]
      ],
      plots:[
        {title:'Fourier amplitudes',xLabel:'Bin k',yLabel:'Unitary magnitude',yLog:true,series:[
          {name:'Start',x:idx,y:initial.map(visible),style:'scatter'},
          {name:'Final',x:idx,y:final.map(visible),style:'both'}
        ]},
        {title:'Separation from the repeat',xLabel:'Update',yLabel:'Euclidean norm',yLog:!zero,
          series:zero?[{name:'Trial distance',x,y:history.map(row=>row.separation)}]:curves.filter(s=>s.y.some(v=>v!==null))}
      ],
      notes:[
        'A triad with ε = 0.05 settles for 256 updates before lifting. The untouched ring follows the triad independently. Lift error is their largest discrepancy.',
        mode===4?'Mode 4 stays in the repeated sector. The trial can depart from the control with zero transverse distance.':
          'Bins 0, 4 and 8 repeat the triad. Bins 2, 6 and 10 form U₂. Odd bins share the real block U₁₃. Their combined norm is d⊥.',
        ...(axis==='imag' && delta>0 && (mixed || mode%2===1) ? [mixed
          ? 'Adding 0.001 of the unit mode 6 wave to mode 1 and renormalizing breaks the half-turn conjugation symmetry. The initial disturbance norm is unchanged.'
          : 'An odd imaginary wave obeys zⱼ₊₆ = conjugate(zⱼ). This symmetry keeps the imaginary part out of even bins. Maximum residual '+fmt(Math.max(...history.map(r=>r.halfShiftError)))+'.'] : []),
        ...(zero ? ['The test ring and its control start identically. Spectral amplitudes below 10⁻¹³ are hidden.'] :
          ['Dots sample the deck blocks every five steps and at the end. Log plots omit values below 10⁻¹³ and linear estimates above the initial ring norm. JSON retains raw values.'])
      ],
      optional:{config,initialTriad:ref.slice(0,3),fixedResidual,initial,final,history,worstControl}
    }
  }
}
export const instruments = [instrument]
