// The browser observer consumes only the saved sample arrays. No model startup.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {reading, scan} from '../web/focus-run.js'

function near(a,b,tolerance=2e-14) {
  assert(Number.isFinite(a) && Number.isFinite(b) && Math.abs(a-b) <= tolerance,
    'Expected '+a+' within '+tolerance+' of '+b)
}
const ids = [0,1,2], alpha = 2 * Math.PI / 3
function fixture(m,phi) {
  const s = {t:[0],delta:[0],dot_vec_macro:[1],dot_vec_chiral:[1]}
  for (const j of ids) {
    s['mag'+j] = [m[j]]
    s['arg'+j] = [phi[j]]
    for (const prefix of ['Z_macro','Z_chiral','Z_vec']) s[prefix+j] = [j ? 0 : 1]
  }
  return s
}
const same = [0,0,0], ones = [1,1,1]
for (const scale of [Number.MIN_VALUE,1e-280,1,1e275,Number.MAX_VALUE]) {
  const r = reading(fixture(ones.map(x=>x*scale), same), 0)
  assert(r.valid)
  near(r.alignment,1); near(r.imbalance,0); near(r.commonShare,1); near(r.residualShare,0)
}
const lone = reading(fixture([0,3,0], same),0)
near(lone.alignment,1); near(lone.imbalance,1); near(lone.commonShare,1/3)
const split = fixture(ones,[0,alpha,-alpha])
split.coherence = [1]
const s0 = reading(split,0)
near(s0.coherence,1); near(s0.alignment,0); near(s0.imbalance,0); near(s0.commonShare,0)
assert.equal(scan(split).balanced,1)
assert.equal(scan(split).examples.balancedUnaligned.index,0)
const nearLock = reading(fixture(ones,[0,1e-11,0]), 0)
near(nearLock.residualShare,2e-22/9,1e-35)
for (const sample of [fixture(same,same),fixture([-1,0,3], same),
  fixture(ones,[NaN,0,1]),fixture(ones,[null,1,0]),fixture([Infinity,1,2], same),{}]) {
  const r = reading(sample,0)
  assert(!r.valid)
  assert.equal(r.commonShare,null)
  assert.equal(r.alignment,null)
  assert.equal(r.imbalance,null)
  assert.equal(r.residualShare,null)
}
assert.equal(scan(null).total,0)
assert.equal(reading(split,-1).valid,false)
assert.equal(reading(split,1).valid,false)
assert.throws(()=>scan(split,{minAlignment:1.01}),RangeError)
const weak = fixture(ones,same)
weak.Z_macro0 = [1e-13]
assert.equal(reading(weak,0).deltaValid,false)
assert.equal(scan(weak).nearDelta,0)
assert.equal(scan(weak).both,1)
weak.Z_macro0 = [1e-12]
assert.equal(reading(weak,0).deltaValid,true)
assert.equal(scan(weak).all,1)
delete weak.Z_vec1
assert.equal(reading(weak,0).deltaValid,false)

const name = '../runs/20261224-221506-46baac/result.json'
const {series:s,params} = JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'))
assert.equal(params.seed,24); assert.equal(params.g,.6625); assert.equal(params.lambda_phase,0)
Object.values(s).forEach(Object.freeze)
Object.freeze(s)
const summary = scan(s)
assert.deepEqual([summary.total, summary.valid, summary.deltaValid, summary.aligned,
  summary.balanced,summary.nearDelta,summary.both,summary.all],
  [5000,5000,2322,4898,635,133,635,118])
assert.equal(summary.best.index,314)
assert.equal(summary.peakShare.index,346)
assert.equal(summary.peakImbalance.index,1063)
assert.equal(summary.examples.nearOnly.index,10)
assert.equal(summary.examples.all.index,105)
near(reading(s,554).commonShare,.9998586241991122)
near(reading(s,1063).commonShare,.6256699110683561)
assert.equal(reading(s,3700).delta,0)
assert.equal(reading(s,3700).deltaValid,false)

// Independently project onto the three normalized Fourier rows at every sample.
let error = 0, over99 = 0, over99andNear = 0
const sum = v=>v.reduce((a,b)=>a+b,0)
for (let i=0; i<s.t.length; i++) {
  const r = reading(s,i)
  assert(r.valid)
  near(r.delta,r.macro-r.chiral)
  const power = sum(r.magnitudes.map(x=>x*x))
  const projected = ids.map(k=>{
    const a = sum(ids.map(j=>r.magnitudes[j]*Math.cos(r.angles[j]-alpha*j*k)))
    const b = sum(ids.map(j=>r.magnitudes[j]*Math.sin(r.angles[j]-alpha*j*k)))
    return (a*a+b*b)/(3*power)
  })
  error = Math.max(error,Math.abs(projected[0]-r.commonShare),
    Math.abs(projected[1]+projected[2]-r.residualShare))
  near(r.commonShare+r.residualShare,1)
  near(r.imbalance,Math.hypot(...[Math.sin,Math.cos].map(f=>sum(ids.map(j=>r.magnitudes[j]*f(j*alpha)))))/sum(r.magnitudes))
  if(r.commonShare>=.99) {
    over99++
    if(r.deltaValid && Math.abs(r.delta)<=.05) over99andNear++
  }
  // A single isolated graph step scales transverse components by 1−3g.
  // Never pass modified data to the historical trajectory.
  const x = r.magnitudes.map((m,j)=>m*Math.cos(r.angles[j]))
  const y = r.magnitudes.map((m,j)=>m*Math.sin(r.angles[j]))
  for (const g of [1/3,.6625,2/3,.6668]) {
    const step = v=>v.map(a=>a+g*(sum(v)-3*a))
    const rx=step(x), ry=step(y)
    const measured=reading(fixture(rx.map((a,j)=>Math.hypot(a,ry[j])),rx.map((a,j)=>Math.atan2(ry[j],a))),0)
    near(measured.commonShare,r.commonShare/(r.commonShare+(1-3*g)**2*r.residualShare))
  }
  // Renaming channels, applying a shared complex rotation and changing units
  // cannot change the three magnitude or phase tests.
  const p = ids.map(j=>(j+i)%3)
  const other = reading(fixture(p.map(j=>r.magnitudes[j]*.37),p.map(j=>r.angles[j]+1.87)),0)
  for (const key of ['alignment','imbalance','commonShare']) near(r[key],other[key])
}
assert(error<3e-15)
assert.equal(over99,657); assert.equal(over99andNear,115)
console.log('Focus observer passed. Seed 24, 5,000 samples',{error,over99,over99andNear})
