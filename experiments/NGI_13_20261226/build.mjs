import {read,emit,arcs,ids,dwell} from './common.mjs'
import {mesh} from '../NGI_12_20261226/common.mjs'
import assert from 'node:assert/strict'
function table(file){
 const [keys,...rows]=read(file+'.csv').trim().split('\n')
 return rows.map(line=>Object.fromEntries(line.split(',').map((s,i)=>[keys.split(',')[i],Number.isFinite(+s)?+s:s])))
}
const teachers=table('teachers'),logs=table('relay_log'),all=table('relay'),summary=table('relay_summary')
const orient=table('orientation/fresh'),examples=teachers.map(t=>{
 const log=logs[t.h],actual=all.filter(r=>r.kind==='stable'&&r.h===t.h)
 assert.equal(t.h,log.h);assert.equal(actual.length,6)
 const w=[log.u,log.v],teacher=[t.tu,t.tv]
 const sample=orient.filter(r=>r.h===t.h)
 assert.equal(sample.length,12)
 return {h:t.h,f:t.fav,d:t.dir,teacher,w,td:dwell(teacher),sd:dwell(w),ticks:log.ticks.split(' ').map(Number),header:log.header.split(' ').map(Number),sector:log.sector,sense:log.sense,
   trial:actual.map(a=>[a.policy,a.right]),checks:sample.map(a=>[a.sector,a.sense,a.header,a.ticks,a.u,a.v])}
})
const models=summary.map(({kind,policy,acc,late,correct,lo,hi})=>({kind,policy,acc,late,correct,lo,hi}))
const data={models,examples,ids,arcs,shell:mesh.shell,faces:mesh.faces,N:mesh.N}
emit('Relay.html',read('relay.tpl').replace('/*DATA*/',()=>JSON.stringify(data)).replace('/*CORE*/',()=>['geometry','timing'].map(k=>read('../NGI_12_20261226/'+k+'.mjs').replace('export function','function')).join('\n')))
