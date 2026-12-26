import {D,rules,prepare,orders,live,read,wrap} from './six.mjs'
import {writeFileSync} from 'node:fs'
const rows=[]
for(const phase of [-30,45,90,130])for(const [name,rule] of Object.entries(rules))for(const {start,direction} of orders){
 const [a,b]=prepare(phase*D)
 const counts=live(a,b,rule,{start,direction}),x=read(counts,rule)
 const verdict=x.w===null?x.reason:x.start===start&&x.direction===direction&&Math.abs(wrap(x.w-phase*D))<.04?'correct':'wrong'
 rows.push({name,phase,start,direction,counts,guess:x.start,spin:x.direction,angle:x.w===null?null:x.w/D,period:counts.reduce((s,v)=>s+v,0)/3,verdict})
}
writeFileSync('demo.json',JSON.stringify({rows},null,1)+'\n')
console.table(rows.filter(r=>r.direction===1&&r.start===0))
