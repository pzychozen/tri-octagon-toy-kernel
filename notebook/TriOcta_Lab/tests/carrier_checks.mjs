// Run from TriOcta_Lab with node tests/carrier_checks.mjs.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {compute} from '../web/portal-math.js'
import {details,traces} from '../web/portal.js'
const dir=new URL('../../042_Portal_Geometry/',import.meta.url)
function records(path,fn){
  const [head,...rows]=readFileSync(new URL(path+'.csv',dir),'utf8').trim().split(/\r?\n/)
  const keys=head.split(',')
  for(const row of rows){
    const cols=row.split(',')
    fn(Object.fromEntries(keys.map((key,j)=>[key,Number(cols[j])])))
  }
}
let largest=0,checks=0
function close(x,y,tol=5e-15){
  const d=Math.abs(x-y)
  if(!(d<=tol))throw Error('error '+d+' comparing '+x+' with '+y)
  largest=Math.max(largest,d);checks++
}
const base={grid:'both',mask:2,write:64,amount:.025,precision:'paired',floor:1e-9}
function study(view,p={}){
  const result=compute({...base,view,...p})
  assert.equal(result.rows.length,257)
  assert.equal(result.N,(p.grid||base.grid)==='both'?192:96)
  for(const row of result.rows)assert.equal(row.length,result.columns.length)
  for(const col of Object.values(traces[view]).flat())assert(col[0]<result.columns.length)
  const d=details(result,23)
  for(const row of d.rows)assert.equal(row.length,d.columns.length)
  return result
}
const carriers=study('carrier-study')
assert.deepEqual([carriers.cutPre,carriers.cutTwin],[192,192])
assert.equal(carriers.rows[23][4],192)
for(let k=0;k<18;k++){
  assert.equal(carriers.map[23][k][1],k&1&&k<16?192:0)
  for(const tr of carriers.trials)assert.equal(tr.values[k][0],0)
}
records('carrier_study/memory_traces',r=>{
  const t=carriers.trials[r.trial]
  const names=['twin','norm','shape','amplitudes','common_phase',null,null,null,
    'relative_phases',null,'relative_geometry',null,'phases',null,'normalized','full','unit_shape','scale_sham']
  names.forEach((name,j)=>{if(name)close(t.values[j][r.lag],r[name])})
})
const full=study('carrier-study',{grid:'original',mask:15})
assert.deepEqual(full.full,Array.from({length:136},(_,i)=>i+3))
assert.equal(full.error,0)
assert.equal(study('carrier-study',{mask:2,floor:1e-14}).rows[23][3],192)
assert.equal(study('carrier-study',{mask:12,floor:1e-14}).rows[23][4],192)
const swap=study('channel-swap')
assert.equal(swap.stronger,49152)
assert.equal(swap.rows[0][11],null)
assert(swap.rows[23][11]>5.017&&swap.rows[23][11]<5.022)
assert.deepEqual(swap.timing.map(x=>[x.t,x.unique,x.ties]),[[21,192,0],[23,192,0],[24,192,0]])
const direct=study('channel-swap',{precision:'direct',floor:1e-14})
assert.deepEqual(direct.rows[23].slice(12,15),[192,192,192])
let maxPrecisionError=0
for(const [i,name] of ['original','fresh'].entries()){
  records('channel_swap/'+name+'_traces',r=>{
    const j=96*i+r.trial,t=r.tick,tr=swap.trials[j],a=tr.values,raw=direct.trials[j].values
    assert.equal(tr.info[5],r.turn_sign)
    const keys=['normal_memory','swapped_memory','change_memory','normal_J','swapped_J',
      'normal_log_ratio','swapped_log_ratio','twin_shift_memory','twin_shift_J','twin_shift_log_ratio']
    keys.forEach((key,k)=>close(a[k][t],r[key]))
    for(let k=0;k<3;k++){
      assert.equal(a[10+k][t],raw[k][t])
      assert.equal(raw[13+k][t],a[k][t])
    }
    assert.equal(raw[0][t],carriers.trials[j].values[2][t])
    close(a[2][t],r.change_memory_50d)
    maxPrecisionError=Math.max(maxPrecisionError,Math.abs(a[2][t]-r.change_memory_50d))
    if(!t){close(a[5][0],-a[6][0]);close(a[3][0],a[4][0]);assert.equal(a[2][0],0)}
  })
}
const other=study('channel-swap',{grid:'fresh',amount:.01,write:32})
assert.notEqual(other.rows[23][1],swap.rows[23][1])
for(const tr of other.trials)assert.equal(tr.info[0],'fresh')
console.log('Carrier and channel checks passed.',checks,'comparisons, max error',largest,
  'max paired separation error against 50-digit replay',maxPrecisionError)
