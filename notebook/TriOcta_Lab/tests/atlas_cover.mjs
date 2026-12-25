import assert from 'node:assert/strict'
import { nativeStep } from '../web/atlas-papers.js'
import { instruments, spectrum, deck, ringStep, linearStep } from '../web/atlas-cover.js'

const [instrument] = instruments
const sites = Array.from({length:12},(_,i)=>i)
const lift = t => sites.map(i=>t[i%3].slice())
const near = (x,y,tol=1e-12)=>assert(Math.abs(x-y)<tol,'Mismatch '+x+' vs '+y)
const hypot = z=>Math.hypot(...z.flat())
const dist = (z,w)=>hypot(z.map((p,i)=>p.map((x,j)=>x-w[i][j])))
const read = (preset,changes={}) => instrument.compute({...instrument.presets[preset].values,...changes})
const row = q=>q.optional.history.at(-1)
const factor = q=>row(q).prediction/q.optional.history.at(-2).prediction

// Direct integer incidence test. Size 2 has doubled neighbors, size 1 cancels.
const lap = x=>x.map((v,i)=>x[(i+1)%x.length]+x[(i+x.length-1)%x.length]-2*v)
for(let m=1;m<=24;m++) for(let d=1;d<=24;d++) {
  const pull = x=>Array.from({length:m},(_,j)=>x[j%d])
  let invariant=true, intertwines=true
  for(let k=0;k<d;k++) {
    const e=Array.from({length:d},(_,j)=>+(j===k))
    const a=lap(pull(e)), b=pull(lap(e))
    invariant &&= a.every((x,i)=>x===a[i%d])
    intertwines &&= a.every((x,i)=>x===b[i])
  }
  assert.equal(invariant,d>m||m%d===0||m===3&&d===2)
  assert.equal(intertwines,m%d===0)
}
assert.deepEqual(lap([1,0,1]),[-1,2,-1])
assert.deepEqual(lap([1,0]),[-2,2])
console.log('Passed 576 cycle pairs including the invariant non-cover (3,2)')

// Independent direct DFT checks the deck projectors on arbitrary complex inputs.
for(let trial=0;trial<20;trial++) {
  const z=sites.map(j=>[Math.sin(j*trial+1),Math.cos(j*j+trial)])
  const f=spectrum(z), decomp=deck(z)
  near(hypot(f),hypot(z))
  for (let k=0;k<12;k++) {
    let real=0,imag=0
    z.forEach(([x,y],j)=>{
      const a=2*Math.PI*j*k/12
      real+=x*Math.cos(a)+y*Math.sin(a)
      imag+=y*Math.cos(a)-x*Math.sin(a)
    })
    near(f[k],Math.hypot(real,imag)/Math.sqrt(12))
  }
  near(decomp.u0,hypot(f.filter((_,i)=>i%4===0)))
  near(decomp.u2,hypot(f.filter((_,i)=>i%4===2)))
  near(decomp.u13,hypot(f.filter((_,i)=>i%2===1)))
  near(decomp.normal,Math.hypot(decomp.u2,decomp.u13))
}
const triad=[[0.1,1.2],[-.4,.6],[.3,-.9]]
const base=lift(triad)
near(hypot(base),2*hypot(triad))
const f=spectrum(base)
assert(f.every((x,i)=>i%4===0?x>0:x<1e-13))
for (const g of [0,.02,.2,.3]) for(const lambda of [0,.001,.1,.5]) {
  const config={eps:.05,g,lambda,k:[1,1.2208964704604097,6.35310346037241]}
  for (const omega of [triad,[[0,0],[.4,.6],[.2,.2]],[[0,0],[0,0],[0,0]]]) {
    near(dist(ringStep(lift(omega),config),lift(nativeStep(omega,config))),0)
  }
  const raw=[[1.25,0],[1.34,0],[2,0]]
  const next=nativeStep(raw,config)
  for(const axis of ['imag','real']) {
    const j=+(axis==='imag')
    const d=sites.map(i=>Math.cos(2*Math.PI*i/12)+.4*Math.sin(Math.PI*i/3))
    const analytical=linearStep(d,raw,next,axis,config)
    const h=1e-5
    const sample=t=>ringStep(lift(raw).map((p,i)=>p.map((x,k)=>x+(k===j?t*d[i]:0))),config)
    const plus=sample(h),minus=sample(-h)
    analytical.forEach((x,i)=>near(x,(plus[i][j]-minus[i][j])/(2*h),1e-9))
  }
}
// Nonlinear scaling matters. An isometric Q=P/2 changes the cubic term.
const config = {eps:.05,g:.2,lambda:0,k:[1,1,1]}
const half = z=>z.map(p=>p.map(x=>x/2))
assert(dist(ringStep(half(base),config),half(lift(nativeStep(triad,config))))>0.01)
console.log('DFT and deck projectors, P versus Q, zero convention and derivative checks passed')

const [stable,unstable,other,along,sheets,control]=instrument.presets.map((p,i)=>read(i))
near(factor(stable),0.948919213,1e-8)
near(factor(unstable),1.094226451,1e-8)
near(factor(other),0.791636132,1e-7)
assert(row(unstable).normal>.19 && row(other).normal<1e-13)
assert(row(along).normal<1e-13 && row(along).separation>1e-5)
assert(row(sheets).u2>1e-6 && row(sheets).u13<1e-13)
assert(row(control).normal===0)
const mixed=read(6)
near(mixed.optional.history[0].normal,other.optional.history[0].normal,1e-15)
assert(mixed.optional.history[0].halfShiftError>1e-9)
assert(mixed.optional.history[14].normal<1e-6 && row(mixed).normal>2e-4)
assert(other.optional.history.every(r=>r.halfShiftError<1e-14))
for(const mode of ['1','3','5']) for(const delta of [.00001,.02]) {
  const trial=read(2,{mode,delta})
  assert(trial.optional.history.every(r=>r.halfShiftError<1e-14))
}
console.log('Mixed wave d⊥ at 0,14,110',...[0,14,110].map(i=>mixed.optional.history[i].normal))
for (const out of [stable,unstable,other,along,sheets,control,mixed]) {
  assert(out.optional.fixedResidual<1e-13)
  assert(out.optional.worstControl<1e-13)
  for(const p of out.plots)for(const s of p.series) {
    assert.equal(s.x.length,s.y.length)
    assert(s.y.some(x=>Number.isFinite(x)))
    assert(s.y.every(x=>x===null || Number.isFinite(x)&&(!p.yLog||x>0)))
  }
}
// Uniform base has independent closed-form radial and angular multipliers.
for (const mode of [1,2,3,4,5,6]) for(const g of [0,.2,.3]) for(const lambda of [0,.001,.5,.55]) {
  for (const axis of ['imag','real']) {
    const q=read(0,{base:'unit',axis,mode,g,lambda,delta:.01,steps:12})
    const eig=-4*Math.sin(Math.PI*mode/12)**2
    const amp=axis==='real'?0.9+g*eig:(1+3*lambda*eig)*(1+g*eig)
    const expected=.01*Math.abs(amp)**12
    near(row(q).prediction,expected,1e-9*Math.max(1,expected))
  }
}
console.log('144 unit-branch controls passed. Stable and growing late tangent ratios',factor(stable),factor(unstable))
console.log('At identical g=.3 and λ=.5, mode 6 and 1 final normal distances',row(unstable).normal,row(other).normal)
