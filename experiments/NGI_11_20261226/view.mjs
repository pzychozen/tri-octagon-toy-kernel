import {readFileSync,writeFileSync} from 'node:fs'
import {out} from './common.mjs'
const csv=p=>{
 const [cols,...rows]=readFileSync(p,'utf8').trimEnd().split(/\r?\n/).map(s=>s.split(','))
 return rows.map(r=>Object.fromEntries(cols.map((key,j)=>[key,r[j]===''?null:isNaN(+r[j])?r[j]:+r[j]])))
}
const json=name=>JSON.parse(readFileSync(out+'/'+name+'.json','utf8'))
const snap=csv('shape/summary.csv').filter(r=>r.policy==='moving')
const paths=csv('shape/paths.csv')
const avg=Array.from({length:160},(_,j)=>{
 const v=paths.filter(r=>r.b===Math.floor(j/32)&&r.i===(1+j%32)*256)
 if(v.length!==32)throw Error('expected all angle histories')
 return [0,2,3].map(n=>['l','r'].map(side=>v.reduce((s,r)=>s+r[side+n],0)/v.length))
})
const data={snap,avg,trans:csv('guard/transfer.csv'),shuffle:csv('transfer/shuffle.csv'),price:json('price'),
 links:csv(out+'/link_summary.csv'),series:json('link_examples'),sparse:csv(out+'/sparse.csv'),phase:csv(out+'/phase.csv')}
writeFileSync(out+'/Inspector.html',readFileSync('viewer.tpl','utf8').replace('/*evidence*/',JSON.stringify(data)))
