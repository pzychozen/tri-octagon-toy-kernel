import {writeFileSync,readFileSync,mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame} from '../web/cube-math.js'
import {fit,score} from '../web/portal-mirror.js'
import {waits,windows,relay,returnRows,contrast} from '../web/portal-return.js'
const dir=new URL('../../042_Portal_Geometry/gated_pair/return/',import.meta.url)
mkdirSync(dir,{recursive:true})
const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const plan=windows(frame({vertices:ref.shell,faces:ref.faces}))
assert(plan.incoming.concat(plan.outgoing).every(q=>q.enabled))
const seed=42044097+2000,rows=returnRows(seed),archive=[]
const csv=['case,wait,outer_accuracy,inner_close,inner_accuracy,correct,ties,wrong,median_abs_outer,max_delta_rho,max_delta_proximity,max_abs_inner']
const configs=[{}, {clock:'ind'}, {blocked:true}, {cut:true}, {message:'phase'}, {erase:true}, {freeze:'rho'}, {freeze:'prox'}]
for(const [id,arm] of configs.entries()){
  const cfg={clock:'sync',...arm}
  const r=rows.map(row=>[-1,1].map(s=>relay(row,plan,s,cfg)))
  const phases=['pair,wait,outer_neg,outer_pos,inner_close_neg,inner_close_pos,inner_neg,inner_pos,max_delta_rho,max_delta_proximity']
  const measurements=waits.map((wait,i)=>{
    const dif=r.map(([q,p],j)=>{
      const d=contrast(p[i],q[i])
      phases.push([j,wait,q[i].outer,p[i].outer,q[i].atClose,p[i].atClose,q[i].inner,p[i].inner,d.rho,d.proximity].join(','))
      return d
    }).slice(256)
    const assess=k=>{
      const scalar=r.flatMap(pair=>pair.map((a,z)=>[a[i][k],2*z-1]))
      const rule=fit(scalar.slice(0,512))
      return {...score(scalar.slice(512),rule),rule}
    }
    const outer=assess('outer'),close=assess('atClose'),inner=assess('inner')
    const max=k=>Math.max(...dif.map(a=>Math.abs(a[k])))
    const o=dif.map(a=>Math.abs(a.outer)).sort((a,b)=>a-b)
    const gap=(o[255]+o[256])/2,rho=max('rho'),prox=max('proximity'),peak=max('inner')
    csv.push([id,wait,outer.accuracy,close.accuracy,inner.accuracy,inner.correct,inner.ties,inner.wrong,gap,rho,prox,peak].join(','))
    if(cfg.cut||cfg.blocked)assert.equal(peak,0)
    return {wait,outer,close,inner,gap,rho,prox,peak}
  })
  archive.push({id,cfg,measurements})
  console.log(id,csv.slice(-waits.length).filter((_,j)=>[3,5,9].includes(j)).join('\n'))
  writeFileSync(new URL('return_'+id+'.csv',dir),phases.join('\n')+'\n')
}
writeFileSync(new URL('scores.csv',dir),csv.join('\n')+'\n')
writeFileSync(new URL('../web/portal-return-data.json',import.meta.url),JSON.stringify({seed,plan,archive}))
await import('./return_spin.mjs')
