import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {compute,defaults,routes} from '../web/portal-math.js'
import {details,presetsByKey,traces} from '../web/portal.js'
const root=new URL('../../042_Portal_Geometry/',import.meta.url)
function csv(file){
  const [head,...rows]=readFileSync(new URL(file+'.csv',root),'utf8').trim().split(/\r?\n/)
  const fields=head.split(',')
  return rows.map(row=>Object.fromEntries(row.split(',').map((s,i)=>[fields[i],s===''?null:Number.isFinite(+s)?+s:s])))
}
let checks=0,maxErr=0
function close(x,y,tol=2e-13){
  checks++
  maxErr=Math.max(maxErr,Math.abs(x-y))
  assert(Number.isFinite(x)&&Number.isFinite(y)&&Math.abs(x-y)<=tol,'difference '+(x-y)+' at '+x+' vs '+y)
}
function run(view,p){
  const d=compute({view,...p})
  for(const r of d.rows)assert.equal(r.length,d.columns.length)
  for(const [,k] of Object.entries(traces[view]))for(const [j] of k)assert(j<d.columns.length)
  const more=details(d,0)
  assert(more.rows.every(row=>row.length===more.columns.length))
  return d
}
const base=run('portal',presetsByKey.original)
for(const r of csv('default_aligned')){
  for(const [j,k] of Object.entries({1:'a_j',2:'b_j',3:'a_h',4:'b_h',5:'energy',6:'cancellation',
    7:'center',8:'a_k',9:'b_k',10:'a_p',11:'b_p',14:'intrinsic'}))close(base.rows[r.step][j],r[k])
}
for(const r of csv('baselines')){
  const d=run('portal',{...defaults,steps:6000,alpha:r.alpha,mk:r.mutual_k})
  assert.equal(d.s5,r.s5_samples);close(d.mean,r.mean_center);close(d.sd,r.std_center)
}
const flip=run('portal',presetsByKey.signflip)
for(const r of csv('birth_sign')){close(flip.rows[r.tick][1],r.J_A);close(flip.rows[r.tick][2],r.J_B)}
const map=run('stability',{slice:2})
assert.deepEqual([map.slots,map.unique,map.stable,map.uniqueStable,map.fallbacks],[105,91,102,88,9])
const slots=csv('sweep_slots')
for(const [j,r] of map.detail.rows.entries()){
  const [slice,,tk,alpha,mk,damping,regime,energy,trapping,cv,near,corr,fallback,opp,hA,hB,drift]=r
  const x=slots.find(s=>s.slice===slice&&s.throat_k===tk&&s.alpha===alpha&&s.mutual_k===mk&&s.damping===damping)
  assert(x,'slot '+j);assert.equal(regime,x.regime);assert.equal(fallback,x.fallback==='True')
  for(const [a,b] of [[energy,x.late_energy],[trapping,x.late_trap],[cv,x.e_cv],[near,x.both_near_pct],
    [corr,x.corr],[opp,1],[hA,x.ah_mean],[hB,x.bh_mean],[drift,x.max_drift]])close(a,b,3e-11)
}
const path=csv('route_checks'),metrics={k:1,h:2,zmem:3,angle:4,J:5,log_r2_r0:6}
for(const [test,change,amount] of [['phase+','turn',.05],['phase-','turn',-.05],['radial+','scale',.05]]){
  for(const route of Object.keys(routes)){
    const d=run('phase-probe',{change,amount,route,steps:64,floor:1e-12})
    for(const rec of path.filter(r=>r.route===route&&r.test===test))close(d.rows[64][metrics[rec.measure]],rec.signed_at_write)
    if(route==='blocked')assert.equal(d.peak,0)
  }
}
for(const x of csv('reflection').filter(r=>r.setting==='settled')){
  const d=run('phase-probe',{change:x.change==='small_turn'?'turn':x.change==='half_turn'?'half':x.change,amount:.05,
    route:'both',steps:512,floor:1e-12})
  assert.equal(d.first,x.first_B_tick??-1);close(d.peak,x.max_B_dOmega)
  close(Math.max(...d.rows.map(r=>Math.abs(r[2]))),x.max_B_dh)
}
function trials(d){
  return new Map(d.trials.map(t=>[t.info.join('/'),t.values]))
}
const short=run('after-link',presetsByKey.short)
assert.deepEqual(short.rows[256].slice(1,6),[96,0,0,96,96])
assert.equal(short.rows[512][2],96)
const byId=trials(short)
for(const r of csv('disconnected_trials')){
  const v=byId.get([r.donor,r.receiver,r.timing,r.bit,r.bit].join('/'))
  for(const [k,key] of Object.entries({0:'own_mem',2:'paired_mem',3:'paired_k',4:'paired_h',5:'paired_ratio',6:'origin'}))close(v[k][r.lag],r[key])
}
const clock=csv('clock_trials')
for(let age=1;age<=4;age++){
  const lookup=age===4?byId:trials(run('after-link',{...presetsByKey.short,age}))
  for(const r of clock.filter(x=>x.age===age)){
    const v=lookup.get([r.donor,r.receiver,r.timing,r.bit,r.bit].join('/'))
    close(v[1][r.lag],r.mem)
  }
}
const history=csv('pair_trials')
for(const sourceMode of ['open','blocked','foreign']){
  const d=run('after-link',{...presetsByKey.common,sourceMode}),lookup=trials(d)
  if(sourceMode==='blocked')assert(d.rows.every(r=>r[2]===128))
  if(sourceMode==='open')assert.equal(d.rows[256][1],128)
  if(sourceMode==='foreign')assert(d.rows.every(r=>r[1]===r[3]))
  for(const r of history.filter(s=>s.trial===sourceMode)){
    const v=lookup.get([r.donor,r.receiver,0,r.assigned,r.played].join('/'))
    for(const [k,key] of Object.entries({0:'dzmem',3:'dk',4:'dh',5:'dlog_ratio',6:'ID_decoded'}))close(v[k][r.lag],r[key])
  }
}
const settings={floor:1e-9,base:62,lag:256,amount:.025,write:64,measure:0,branch:1}
const timing=run('clock-test',settings)
assert.equal(timing.wins,192);assert.equal(timing.ties,0)
for(const x of csv('alignment_scores')){
  const r=timing.rows[(x.W-62)*4+x.k-1]
  assert.deepEqual(r.slice(1,5),[x.W,x.k,x.gap,+(x.aligned==='True')])
  close(r[5],x.median_error,2e-15);close(r[6],x.max_error,2e-15)
  assert.deepEqual(r.slice(7,12),[x.best_of_48,x.tied_of_48,x.correct,x.unresolved,x.wrong])
}
const assays=[run('reset-test',settings),run('reset-test',{...settings,measure:1})]
const frames=new Map(assays[0].trials.map(t=>[t.info.join('/'),t.values]))
const groups=['intact','once','repeated','memory_and_omega']
for(const x of csv('regeneration_trials')){
  const data=frames.get([x.donor,x.receiver,x.delay,x.bit].join('/'))
  for(const [i,key] of groups.entries()){
    close(data[2*i][x.lag],x[key+'_mem'],5e-15);close(data[2*i+1][x.lag],x[key+'_h'],5e-15)
  }
  close(data[9][x.lag],x.convolution,5e-15)
}
for(const x of csv('regeneration_scores')){
  const r=assays[+(x.measure==='h')].rows[x.lag],j=groups.indexOf(x.branch)
  assert.equal(r[1+j],x.correct);assert.equal(r[5+j],x.unresolved)
  close(r[9+j],x.median_abs,5e-15)
}
assert.deepEqual(assays[0].full,Array.from({length:136},(_,i)=>i+3))
assert(assays[0].residual<1e-15)
console.log('Portal checks passed,',checks,'numerical comparisons. Largest absolute difference',maxErr)
