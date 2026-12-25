// New, independent cohorts. All aggregate rules are loaded before generating any test outputs.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame} from '../web/cube-math.js'
import {standard,schedule} from '../web/portal-gate-math.js'
import {setup,dual,startRows,score} from '../web/portal-mirror.js'
import {windows,relay,returnRows,waits} from '../web/portal-return.js'
const json=file=>JSON.parse(readFileSync(new URL(file,import.meta.url)))
const ref=json('../../043_Monster_Cube/geometry.json'),F=frame({vertices:ref.shell,faces:ref.faces})
const mir=json('../web/portal-mirror-data.json'),ret=json('../web/portal-return-data.json')
const plan=schedule(F,standard()),back=windows(F)
const seed=77429013,rows=startRows(seed,512),trips=returnRows(seed+110).slice(0,512)
const data=['seed,study,arm,lag,shared_sd,independent_sd,correct,unresolved,wrong,accuracy']
function record(study,arm,lag,shared,sigma,a){
  data.push([study==='return'?seed+110:seed,study,arm,lag,shared,sigma,a.correct,a.ties,a.wrong,a.accuracy].join(','))
}
for(const id of [0,4,6,8,16,20,22,24,27,28,29,32,33]){
  const cfg=mir.archive[id],model=cfg.measurements.at(-1).rule
  const errors=[ [0,0] ]
  if([4,6,20,22,28,33].includes(id))errors.push([1,0],[0,cfg.arm==='I'?1e-9:1e-7],[0,cfg.arm==='I'?1e-8:1e-6])
  for(const [shared,sigma] of errors){
    const obs=rows.flatMap(r=>{
      const prepared=setup({...cfg,shared,sigma},r)
      return [r.order,-r.order].map(s=>[dual(prepared,cfg,plan,s).phases.at(-1),s])
    })
    const result=score(obs,model)
    record('faces',id,4096,shared,sigma,result)
    if([20,22,33].includes(id)&&!sigma)assert.equal(result.correct,1024)
  }
}
for(const {id,cfg,measurements} of ret.archive){
  const obs=trips.flatMap(r=>[r[0].order,-r[0].order].map(s=>[relay(r,back,s,cfg),s]))
  for(const [i,lag] of waits.entries()){
    for(const field of ['inner','outer']){
      const result=score(obs.map(([y,s])=>[y[i][field],s]),measurements[i][field].rule)
      record('return',id+'_'+field,lag,0,0,result)
      if(lag===4096&&field==='inner')assert.equal(result.ties,1024)
    }
  }
}
writeFileSync(new URL('../../042_Portal_Geometry/gated_pair/holdout.csv',import.meta.url),data.join('\n')+'\n')
console.log(data.length-1,'frozen model checks completed')
