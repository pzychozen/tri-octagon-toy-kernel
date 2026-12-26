// Follow-up using fresh clocks and a different demand split. Frozen decoder.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {tape,stream,schedules,planes} from './wire.mjs'
const url=s=>new URL(s,import.meta.url),read=s=>readFileSync(url(s),'utf8').replaceAll('\r','')
const [keys,...data]=read('../frozen.csv').trim().split('\n').map(s=>s.split(','))
const rows=data.filter(r=>r[0]==='holdout').map(r=>Object.fromEntries(keys.map((k,i)=>[k,i<2?r[i]:+r[i]])))
const N=1200,arms=['copy','avoid','longest','uniform']
const history=[],summary=[]
const sum=a=>a.reduce((s,x)=>s+x,0),avg=a=>sum(a)/a.length
const ci=a=>{
 const value=avg(a),d=1.972*Math.sqrt(avg(a.map(x=>(x-value)**2))/(a.length-1))
 return [value,value-d,value+d]
}
for(const mode of [...new Set(rows.map(r=>r.mode))]){
 const group=rows.filter(r=>r.mode===mode),cost=3500+360*(mode==='long'?240:24)+360+4096
 assert.equal(group.length,192)
 for(const row of group){
   const v=schedules(row),input=tape({...row,h:row.h+30000},N)
   assert.deepEqual(planes(v.copy),planes([row.scalarU,row.scalarV]))
   for(const arm of arms){
     const s=stream(input,planes(v[arm]))
     history.push({h:row.h,mode,arm,accuracy:s.right/N,correct:s.right,end:s.endpoint,active:s.pulses,
       ticks:cost+s.length,n0:s.n0,n1:s.n1,n2:s.n2,e0:s.e0,e1:s.e1,e2:s.e2})
   }
 }
 const find=arm=>history.filter(r=>r.mode===mode&&r.arm===arm)
 const copy=find('copy')
 for(const arm of arms){
   const a=find(arm),[acc,lo,hi]=ci(a.map(s=>s.accuracy)),[heldMinus,low,high]=ci(a.map((s,i)=>copy[i].accuracy-s.accuracy))
   summary.push({mode,arm,acc,lo,hi,heldMinus,low,high,perTick:acc*N/a[0].ticks,setup:cost,observerSteps:N*12})
 }
 console.log(mode,summary.filter(t=>t.mode===mode).map(t=>[t.arm,t.acc,t.heldMinus]))
}
const csv=a=>[Object.keys(a[0]).join(','),...a.map(r=>Object.values(r).join(','))].join('\n')+'\n'
for(const [path,a] of [['holdout.csv',summary],['holdout_histories.csv',history]]){
 if(process.argv.includes('--save'))writeFileSync(url(path),csv(a))
 else assert.equal(read(path),csv(a),path)
}
console.log('Holdout',history.length,'streams')
