import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {instruments,nativeStep,sectorWidth} from '../web/atlas-papers.js'
import {entryCheck} from './atlas_papers_interval.mjs'

const [turn,branch]=instruments
const run=(tool,options={})=>tool.compute({...tool.presets[0].values,...options})
const close=(a,b,tol=1e-12)=>assert(Math.abs(a-b)<tol,a+' vs '+b)
for(const instrument of instruments) for(const preset of instrument.presets){
  const out=instrument.compute(preset.values)
  assert.equal(out.plots.length,2)
  for(const plot of out.plots) for(const series of plot.series){
    assert.equal(series.x.length,series.y.length)
    assert(series.x.every(Number.isFinite))
    assert(series.y.every(y=>y===null || (Number.isFinite(y) && (!plot.yLog||y>0))))
  }
}

// Prestages of (0,i,1) remain exact at the chosen coefficients. Arg0(0)
// contributes a full neighbor term to the kick of the second channel.
const q={eps:.1,g:0,k:[1,1,1],lambda:.1}
const atZero=nativeStep([[0,0],[0,1],[1,0]],q)
close(atZero[1][0],-Math.sin(.2))
close(atZero[1][1], Math.cos(.2))
close(atZero[2][1],-Math.sin(.1))
const z=[[1,2],[3,5],[-1,0]]
assert.deepEqual(nativeStep(z,{...q,eps:0,g:1,lambda:0}),[[1,3],[-3,-3],[5,7]])
const ph=t=>[Math.cos(t),Math.sin(t)]
close(sectorWidth([ph(-3.1),ph(3.1),ph(Math.PI)]),2*Math.PI-6.2)
close(sectorWidth([ph(0),ph(2*Math.PI/3),ph(-2*Math.PI/3)]),4*Math.PI/3)

const exact=entryCheck()
const box=entryCheck(10n**9n)
assert(exact.turn[0]*10n**10n>110760731n*exact.S)
assert(exact.turn[1]*10n**10n<110760732n*exact.S)
for(let n=0;n<=41;n++) for(let i=0;i<3;i++) for(let d=0;d<2;d++){
  const [lo,hi]=exact.orbit[n][i][d], [a,b]=box.orbit[n][i][d]
  assert(a<=lo && hi<=b)
}

// Optional read-only cross-check of overlap with all 252 source intervals.
// Supply the path to TC's data/CERTIFICATE.json as argument 1.
const certificate=process.argv.slice(2).find(arg=>arg!=='--grid')
if(certificate){
  const src=JSON.parse(readFileSync(certificate,'utf8'))
  const den=BigInt(src.denominator)
  assert.equal(den,1n<<512n)
  for(let n=0;n<=41;n++) for(let i=0;i<3;i++) for(let d=0;d<2;d++){
    const [lo,hi]=exact.orbit[n][i][d], [a,b]=src.states[n][i][d].map(BigInt)
    assert(lo*den<=b*exact.S && a*exact.S<=hi*den)
  }
  console.log('All 252 state-coordinate intervals overlap the TC enclosures.')
}

const capture=run(turn), mirror=run(turn,{hand:'mirror'}), across=run(turn,{bearing:171})
const opposed=run(turn,{offset:-1,depth:1})
close(opposed.turn,0)
close(opposed.rows[50].width,Math.PI)
close(Math.hypot(...opposed.rows[50].C),0)
assert(!opposed.rows[50].inside && opposed.entry===92)
assert(capture.turn>.0110760731 && capture.turn<.0110760732)
assert.equal(capture.entry,41)
assert.equal(capture.rows[49].bound,null)
close(capture.rows[50].bound,.475)
assert(mirror.rows.every(r=>r.bound===null))
for(const [i,lo] of [.997219,.997622,.996782].entries()){
  const value=capture.rows[50].radii[i]
  assert(value>lo && value<lo+.000001)
}
close(mirror.turn,-capture.turn)
close(across.turn,capture.turn)
for(const r of capture.rows){
  const n=r.n
  close(r.width,across.rows[n].width)
  close(r.Gamma,-mirror.rows[n].Gamma)
  if(n>=41) assert(r.inside)
  if(n>=50) assert(r.amplitudeError<r.bound)
  if(n<=41) for(const p of [0,1]){
    const avg=side=>box.orbit[n].reduce((s,z)=>s+Number(z[p][side])/Number(box.S),0)/3
    assert(avg(0)<=r.mean[p] && avg(1)>=r.mean[p])
  }
}
const late=run(turn,{steps:400}).rows.at(-1)
assert(Math.hypot(...late.C)<1e-11 && late.E>0 && late.E<.005270)
assert(late.amplitudeError<1e-13)

// Endpoint facts in Paper G, independent of the plotted sign convention.
const end=run(branch), reversed=run(branch,{entrance:'mirror'})
for(const row of [...capture.rows,...end.rows,...end.sweep]){
  close(row.axial+row.hidden+row.bilinear,1)
  assert(row.axial>=0 && row.hidden>=0 && row.bilinear>=0)
}
close(end.rows[0].axial,0)
close(end.rows[0].hidden,1)
assert(end.rows[1].axial>0)
close(end.frame.m1,.4334093508963767)
close(end.frame.lambdaC,.36747639460421354)
for(const r of [end.selected,end.rows[301]]){
  assert(r.Wx>1.3342 && r.Wx<1.3352)
  assert(r.Wy>.8181 && r.Wy<.8190)
  assert(r.Gamma>-.0178 && r.Gamma<-.01645)
}
for(const r of end.rows) for(const key of ['Gamma','Wx','Wy','amplitude']){
  close(r[key],-reversed.rows[r.n][key])
}
assert(end.last<2e-8)
assert(end.rows[301].Wx*end.rows[302].Wx<0)
assert(end.selected.leading>end.selected.amplitude+.03)
for(const point of end.sweep){
  assert(point.defect<1e-11 && point.closure<1e-10)
  if(point.mu>0) assert(point.amplitude>0)
}
for(const mu of [0,.000001,.0025,.004999,.005]){
  const b=run(branch,{mu,entrance:'cycle',steps:80,window:'all',readout:'Gamma'})
  for(const key of ['Gamma','Wx','Wy','amplitude']){
    close(b.rows[0][key],-b.rows[1][key],1e-10)
    close(b.rows[0][key],b.rows[2][key],1e-10)
  }
  if(mu===.000001) close(b.selected.amplitude/b.selected.leading,1,1e-4)
}
const host=run(branch,{entrance:'host'})
assert(host.last<1e-13 && host.rows.every(r=>r.amplitude===0))
assert(host.selected.amplitude>.43)
if(process.argv.includes('--grid')){
  let maxClosure=0,maxResidual=0
  for(let i=0;i<=5000;i++){
    const {selected}=run(branch,{mu:i/1e6,steps:80})
    maxClosure=Math.max(maxClosure,selected.closure)
    maxResidual=Math.max(maxResidual,selected.defect)
  }
  console.log('All 5,001 selectable offsets', {maxClosure,maxResidual})
}
console.log('TURN/TC interval, mirror, cone, amplitude and G/ABC parity, root and host checks passed.')
