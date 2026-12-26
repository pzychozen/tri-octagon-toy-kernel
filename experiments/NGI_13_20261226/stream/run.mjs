import {readFileSync, writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {schedules,tape,stream,planes} from './wire.mjs'
const url=s=>new URL(s,import.meta.url)
const source=readFileSync(url('../teachers.csv'),'utf8').replaceAll('\r','')
const [head,...lines]=source.trim().split('\n')
const studies=lines.map(line=>{const a=line.split(',').map(Number);return Object.fromEntries(head.split(',').map((k,j)=>[k,a[j]]))})
assert.equal(studies.length,192)
const N=1200,prep=3500,train=24*360,transfer=360,quiet=4096,cost=prep+train+transfer+quiet
const specs={copy:{},longest:{},trueTop:{},uniform:{},teacher:{},slip:{},counters:{slip:1},
 late1:{late:1},late6:{late:6},fixedStart:{startTick:0},loss:{loss:.10},
 low:{sigma:1e-10},high:{sigma:1e-8},overlap:{spacing:6},wait:{spacing:24},
 avoid:{},equal_copy:{cap:90},equal_longest:{cap:90},equal_uniform:{cap:90},
 closed:{spring:'off'},phase:{kind:'turn'},open:{spring:'all'}}
const rows=[]
for(const row of studies){
 const {h,fav,dir}=row
 const t=tape(row,N),v=schedules(row)
 v.trueTop=schedules({...row,longest:fav}).longest
 const masks=Object.fromEntries(Object.keys(v).map(k=>[k,planes(v[k])]))
 assert.deepEqual(masks.copy,planes([row.scalarU,row.scalarV]))
 assert.deepEqual(masks.copy,planes([row.nowU,row.nowV]))
 for(const [arm,config] of Object.entries(specs)){
   const s=stream(t,masks[arm.replace(/^equal_/,'')]??masks.copy,config)
   const ticks=s.length+cost
   rows.push({arm,h,fav,dir,longest:row.longest,ac:t.ac,bc:t.bc,start:config.startTick??t.origin,...s,ticks,
      acc:s.right/N,endAcc:s.endpoint/N,rate:s.right/ticks,extraRate:(s.right-.5*N)/ticks})
 }
 if(h%32===31)console.log('Finished',h+1,'histories')
}
const sum=a=>a.reduce((x,y)=>x+y,0),mean=a=>sum(a)/a.length
function ci(x){
 const value=mean(x),se=Math.sqrt(sum(x.map(v=>(v-value)**2))/x.length/(x.length-1))
 return {value,lo:value-1.972*se,hi:value+1.972*se}
}
const byArm=Object.fromEntries(Object.keys(specs).map(arm=>[arm,rows.filter(r=>r.arm===arm)]))
const summary=Object.entries(byArm).map(([arm,a])=>{
 const tot=k=>sum(a.map(r=>r[k])),n=a.length*N,z=ci(a.map(r=>r.acc))
 const e=ci(a.map(r=>r.endAcc)),K=tot('ticks')
 const matched=arm.startsWith('equal_'),ref=byArm[matched?'equal_longest':'longest'],uniform=byArm[matched?'equal_uniform':'uniform']
 const delta=ci(a.map((r,h)=>r.acc-ref[h].acc))
 const base=ci(a.map((r,h)=>r.acc-uniform[h].acc))
 const bps=ci(a.map((r,h)=>r.rate-ref[h].rate))
 return {arm,histories:a.length,packets:n,ticks:K,correct:tot('right'),acc:z.value,lo:z.lo,hi:z.hi,
   endAcc:e.value,endLo:e.lo,endHi:e.hi,available:tot('available'),actual:tot('pulses'),
   off:tot('off'),offRight:tot('offRight'),borrowed:tot('borrowed'),borrowedRight:tot('borrowedRight'),masksWrong:tot('gateErrors'),windowsMeasured:tot('nonempty'),full:tot('full'),touched:tot('covered'),
   correctPerTick:tot('right')/K,aboveChancePerTick:(tot('right')-.5*n)/K,
   deltaLabel:delta.value,labelLo:delta.lo,labelHi:delta.hi,deltaUniform:base.value,uniformLo:base.lo,uniformHi:base.hi,
   deltaLabelRate:bps.value,rateLo:bps.lo,rateHi:bps.hi}
})
const routes=[]
for(const [arm,a] of Object.entries(byArm))for(const route of ['O3','O10','O0','first','second','third']){
  const values=a.map(r=>{
    const i=route==='first'?r.fav:route==='second'?(r.fav+r.dir+3)%3:route==='third'?(r.fav-r.dir+3)%3:['O3','O10','O0'].indexOf(route)
    const n=r['n'+i],e=r['e'+i]
    return {n,e,miss:e/n}
  })
  const n=sum(values.map(v=>v.n)),e=sum(values.map(v=>v.e)),z=ci(values.map(v=>v.miss))
  routes.push({arm,route,n,errors:e,errorFraction:e/n,meanHistoryError:z.value,lo:z.lo,hi:z.hi})
}
const ident=Object.fromEntries(['wire.mjs','../teachers.csv','../../../notebook/TriOcta_Lab/web/portal-math.js','../../../notebook/TriOcta_Lab/web/portal-gate-math.js'].map(path=>[path,createHash('sha256').update(readFileSync(url(path))).digest('hex')]))
const csv=a=>[Object.keys(a[0]).join(','),...a.map(row=>Object.values(row).join(','))].join('\n')+'\n'
const noTeach=byArm.uniform[0].length+prep
const immediateUniform={elapsed:noTeach,rate:mean(byArm.uniform.map(r=>r.right/noTeach)),excess:mean(byArm.uniform.map(r=>(r.right-N*.5)/noTeach))}
const evidence={'histories.csv':csv(rows),'summary.csv':csv(summary),'routes.csv':csv(routes),
 'protocol.json':JSON.stringify({N,prep,train,transfer,quiet,cost,immediateUniform,ident,specs},null,2)+'\n'}
for(const [path,s] of Object.entries(evidence)){
 if(process.argv.includes('--save'))writeFileSync(url(path),s)
 else assert.equal(readFileSync(url(path),'utf8').replaceAll('\r',''),s,path)
}
console.log('Completed',rows.length,'streams and',rows.length*N,'bits')
console.table(summary.map(r=>[r.arm,r.acc,r.endAcc,r.masksWrong,r.correctPerTick]))
