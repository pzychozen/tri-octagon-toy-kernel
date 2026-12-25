import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { instruments } from '../web/atlas-srg.js'

const pick = id => instruments.find(t=>t.id===id)
const near = (a,b,tol=1e-12)=>assert(Math.abs(a-b)<=tol, a+' vs '+b)
for (const instrument of instruments) {
  const defaults = Object.fromEntries(instrument.controls.map(c=>[c.key,c.value]))
  for (const config of [defaults,...instrument.presets.map(p=>p.values)]) {
    const result = instrument.compute(config)
    assert.equal(result.plots.length,2)
    for (const chart of result.plots) for (const s of chart.series) {
      assert.equal(s.x.length,s.y.length)
      assert(s.x.every(x=>Number.isFinite(x) && (!chart.xLog||x>0)))
      assert(s.y.every(y=>Number.isFinite(y) && (!chart.yLog||y>0)))
    }
JSON.stringify(result,(k,v)=>{
      if (typeof v==='number') assert(Number.isFinite(v),instrument.id+' '+k)
      return v
    })
  }
}

const signed = (target,gain,perturb='exact')=>pick('signed-grid').compute({target,gain,perturb}).optional
const limits = {single:0.889066849332978844,same:1.189427271430029358,opposite:1.796277920195400199}
const u = Math.exp(-10)
for (const [target,limit] of Object.entries(limits)) {
  near(signed(target,1).limit,limit,5e-16)
  assert(signed(target,limit-1e-10).hit)
  assert(signed(target,signed(target,1).limit).hit)
  assert(!signed(target,limit+1e-10).hit)
}
assert(!signed('single',1).hit)
assert.deepEqual(signed('same',1).passes.slice(0,2),[[u,0],[u,u]])
assert(!signed('same',1).held)
assert(signed('opposite',1).held)
for (const p of ['plus','minus']) {
  assert(!signed('same',1,p).hit)
  assert(signed('opposite',1,p).hit)
}
// Independently apply the two repeated periodic neighbor incidences on the
// second axis and check every witness continuation against the matrix form.
for (const target of ['same','opposite']) for (const p of ['exact','plus','minus']) {
  for (let i=1;i<=220;i++) {
    const gain = i/100
    const {passes,limit,hit} = signed(target,gain,p)
    if (p==='exact') assert.equal(hit,gain<=limit)
    for (let n=1;n<passes.length;n++) {
      const [x,y] = passes[n-1]
      const step = (a,b)=>{
        const q = gain*(a+(b+b-2*a)/(20*0.6**2)+Math.tanh(a)/10)
        return q === 0 ? 0 : Math.sign(q)*Math.max(u,Math.min(Math.exp(10),Math.abs(q)+1e-6))
      }
      near(passes[n][0],step(x,y),1e-15)
      near(passes[n][1],step(y,x),1e-15)
    }
  }
}
console.log('January grid passed · thresholds, exact zero, 1,320 trial continuations')

const ring = (n,length=1,time=0.02,band=10)=>pick('srg-ring').compute({n,length,time,band})
const pi = Math.PI
for (const length of [0.25,1,2,5]) for (const n of [3,4,5,12,31,63,64,127,256,511,512]) {
  const result = ring(n,length,0.02,128)
  const o = result.optional
  // Sum every nonzero frequency directly using the cosine symbol.
  let expected = 0
  for (let k=1;k<n;k++) {
    const lambda = 2*(n/length)**2*(1-Math.cos(2*pi*k/n))
    expected += lambda**(-1.5)
  }
  near(expected,o.trace,o.trace*5e-12)
  near(o.inverseTrace,(1-1/(n*n))*length**2/12)
  assert(o.bulkSubtracted<0)
  assert(Math.abs(o.trace-o.limit)<o.traceErrorBound)
  assert(n>2*o.bandUsed)
  const [measure,worst,upper] = result.plots[1].series
  for (let j=0;j<measure.x.length;j++) {
    assert(measure.y[j]<=worst.y[j] && worst.y[j]<=upper.y[j]+1e-12)
    const a = (2*pi*j/length)**2*0.01
    const b = 2*(n/length)**2*(1-Math.cos(2*pi*j/n))*0.01
    near(measure.y[j],Math.hypot(Math.sin(a)-Math.sin(b),Math.cos(a)-Math.cos(b)),1e-9)
  }
}
const [errors,bounds] = ring(64).plots[0].series
assert(errors.y.every((x,i)=>x<=bounds.y[i]))
assert(ring(64,1,0).plots[1].series[0].y.every(x=>x===0))
near(ring(64,2).optional.trace/ring(64).optional.trace,8)
console.log('Ring passed · full direct sums, both parities, 510 trace enclosures and modal bounds')

const budget = (r,angle,g,eps)=>pick('intensity-budget').compute({r,angle,g,eps}).optional
const over = budget(2,0,0.2,1)
assert.deepEqual([over.before,over.after,over.initialV,over.finalV],[12,48,6,168])
near(budget(1,120,2/3,0).delta,0)
near(budget(1,120,0.6668,0).delta,0.00240048)
for (const r of [0,0.2,0.7,1,2,2.5]) for (const angle of [0,23,60,90,120,180]) {
  for (const g of [0,1/3,0.6668,1]) for (const eps of [0,0.05,0.4,1]) {
    const o = budget(r,angle,g,eps)
    const common = r*(1+2*Math.cos(pi*angle/180))/3
    const scalar = 1+eps*(1-r*r)
    const expected = 3*common**2*scalar**2+3*(r*r-common**2)*(scalar-3*g)**2
    near(o.after,expected,2e-12)
    near(o.residual,0,2e-12)
    assert(o.graph<=0)
  }
}
console.log('Intensity passed · overshoot, balance and 576 independent common/transverse checks')

// Optional read-only pass over retained source tables. No source code from
// the snapshot is imported. The five CSVs used here contain unquoted fields.
if (process.argv[2]) {
  const snapshot = process.argv[2]
  for (const a of instruments) for (const s of a.sources) {
    assert(readFileSync(join(snapshot,s.path)).length>0)
  }
  function csv(folder,path) {
    const file = join(snapshot,'SRG_REDISCOVERY',folder,'publication/v0.1',path)
    const [header,...rows] = readFileSync(file,'utf8').trim().split(/\r?\n/)
    const keys = header.split(',')
    return rows.map(line=>{
      const parts = line.split(',')
      assert.equal(parts.length,keys.length)
      return Object.fromEntries(keys.map((key,i)=>[key,parts[i]]))
    })
  }
  const sum = (rows,key)=>rows.reduce((a,x)=>a+Number(x[key]),0)
  const one = csv('SIM01_SURVIVING_RECURSIVE_MOTION','runs/C/observations.csv')
  const two = csv('SIM02_REPEATED_DRIVE_AND_RETAINED_STATE','analysis/cross_arm_all_states.csv')
  const three = csv('SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT','analysis/repeated_phase_curves.csv')
  const four = csv('SIM04_FINITE_STEP_COLLECTIVE_SPEED_BOUNDS','analysis/phase_dispersion_bounds.csv')
  const five = csv('SIM05_SIGNED_RADIAL_CANCELLATION_BOUNDS','analysis/phase_dispersion_intervals.csv')
  assert.equal(sum(one,'switches'),14)
assert.equal(two.findIndex(x=>+x.velocity_mean>0),201)
  assert.equal(two.findIndex(x=>+x.position_mean>0),201)
  assert(two.every(row=>+row.bit_hamming===0))
  const residual = Math.max(...three.map(x=>Math.abs(+x.post_mean_speed-x.reconstructed_post_mean_speed)))
  assert(residual<1e-13)
  console.log('Engine C',one.length-1,'steps,',sum(one,'switches'),'switches,',two.length-1,
    'paired successors,',three.length,'speed rows, maximum residual',residual)
  for (const group of ['all_five','new_four']) {
    const [a,b] = [four,five].map(rows=>rows.filter(x=>x.view===group))
    assert.equal(a.length,200)
    assert.equal(b.length,200)
    for (const [i,x] of b.entries()) {
      near(+a[i].post_variance,+x.post_variance,1e-15)
      assert(+x.post_variance < +x.pre_damping_variance)
      assert(+x.J4_variance_lower<= +x.post_variance && +x.post_variance<= +x.RADIAL_4_SIGNED_variance_upper)
      assert(+x.RADIAL_4_SIGNED_variance_upper<= +x.RADIAL_4_UNSIGNED_variance_upper+1e-15)
      assert(+x.P_PROFILE_variance_upper<= +a[i].K_COMPONENT_variance_upper+1e-15)
    }
    const missed = b.filter(x=>x.J4_pre_damping_decrease_class!=='PASS').map(x=>+x.phase)
    assert.deepEqual(missed,group==='all_five'?[]:[17,57])
    const ratio = (rows,key)=>Math.sqrt(sum(rows,key+'_variance_upper')/sum(rows,'post_variance'))
const factors = [ratio(a,'Q_VECTOR'),ratio(a,'K_COMPONENT'),ratio(b,'P_PROFILE'),
      ratio(b,'RADIAL_4_UNSIGNED'),ratio(b,'RADIAL_4_SIGNED')]
    const printed = group==='all_five' ? [18.4623,18.12049,3.88305,2.25293,1.08422] : [15.6041,15.23181,3.80087,2.17389,1.07807]
    factors.forEach((x,i)=>near(x,printed[i],0.00005))
    console.log(group,'aggregate SD factors',factors,'missed',missed)
  }
}
