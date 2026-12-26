import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import {gzipSync,gunzipSync} from 'node:zlib'
import {history,K,worlds,policies,masks} from './experiment.mjs'
import {ci,avg,sum,dwell,label,zero} from '../../NGI_13_20261226/common.mjs'
const first=new URL('../../NGI_13_20261226/teachers.csv',import.meta.url)
const [names,...src]=readFileSync(first,'utf8').trim().split(/\r?\n/)
const fields=names.split(','),workers=5
const bank=src.map(line=>Object.fromEntries(line.split(',').map((v,i)=>[fields[i],+v])))
assert.equal(bank.length,192)
const save=(file,rows)=>{
 const fields=Object.keys(rows[0])
 const txt=[fields.join(','),...rows.map(r=>fields.map(k=>{
   assert(r[k]!==undefined&&(typeof r[k]!=='number'||Number.isFinite(r[k])))
   return r[k]
 }).join(',')),''].join('\n')
 const out=new URL(file,import.meta.url)
 const zip=file.endsWith('.gz')
 if(process.env.TRAFFIC14_WRITE==='1')writeFileSync(out,zip?gzipSync(txt):txt)
 else {
   const b=readFileSync(out)
   assert.equal(txt===(zip?gunzipSync(b):b).toString().replaceAll('\r',''),true,'Evidence mismatch '+file)
 }
 console.log(process.env.TRAFFIC14_WRITE==='1'?'Saved':'Verified',file,rows.length)
}
function exact(){
 const grids=[]
 const base=dwell(zero)[0]
 const ticks=m=>[0,1,2].map(j=>m.filter(a=>a===j).length)
 const flat=ticks(masks[3])
 let tested=0,bound=0
 for(let k=0;k<3;k++){
  const d=dwell(label(k).map(x=>-x)),L=base-d[k],t=ticks(masks[k])
  for(let i=0;i<=60;i++)for(let j=0;j<=60-i;j++){
   const n=[i,j,60-i-j],mean=sum(d.map((q,i)=>q*n[i]))/60
   const residual=Math.abs((mean-base)-L/2*(1-n[k]/20))
   bound=Math.max(bound,residual)
   tested++
  }
  const cuts=t.map((q,i)=>i===k?'':(q-flat[i])/(q-flat[i]+flat[k]-t[k])).filter(x=>x!=='')
  grids.push({avoid:k,base,low:d[k],high:d[(k+1)%3],flat:flat.join('-'),ticks:t.join('-'),
   minThreshold:Math.min(...cuts),maxThreshold:Math.max(...cuts)})
 }
 assert(tested===5673&&bound<1e-12)
 save('grid.csv',grids)
 console.log({tested,bound})
}
const elapsed=K*12,joined=3500+384+8640+960+360+4096+elapsed
const guarded=3500+128+8196+325+4096+960+360+4096+elapsed
const diagnostic=guarded+325+4096
function summarize(rows){
 const summary=[]
 for(const kind of worlds){
   const arm=p=>rows.filter(r=>r.kind===kind&&r.policy===p)
   const fixed=arm('fixed'),uni=arm('uniform')
   for(const policy of policies){
    const g=arm(policy),n=g.length,m=n*K
    const values=k=>g.map(v=>v[k]),total=k=>sum(values(k)),maximum=k=>Math.max(...values(k))
    const vs=control=>ci(g.map((v,i)=>100*(v.right-control[i].right)/K))
    const [diffU,loU,hiU]=vs(uni),[diffF,loF,hiF]=vs(fixed)
    const [diffContact,loContact,hiContact]=ci(g.map((v,i)=>100*(v.gates-uni[i].gates)/elapsed))
    const delay=k=>{
     const valid=values(k).filter(x=>x>=0)
     return valid.length?[avg(valid),n-valid.length]:['',n]
    }
    const transition=['change','bursts','rewire'].includes(kind),[pauseLag,pauseMiss]=transition?delay('pauseLag'):['','']
    const [resumeLag,resumeMiss]=transition?delay('resumeLag'):['','']
    const right=total('right'),old=total('switched')
    summary.push({kind,policy,n,m,right,acc:right/m,diffU,loU,hiU,diffF,loF,hiF,contact:total('gates')/(m*12),
     diffContact,loContact,hiContact,per1000:1000*right/n/guarded,withUndo:1000*right/n/diagnostic,
     oldBudget:1000*right/n/joined,flips:total('changes'),paused:total('paused'),
     falsePauseFrac:kind==='neutral'||old===m?'':total('falsePause')/(m-old),staleFrac:old?total('stale')/old:'',
     pauseLag,pauseMiss,resumeLag,resumeMiss,gateErrors:total('gateErrors'),wrongOn:total('wrongOn'),
     parity:total('parity'),pAvoid:total('avoid')/m,accAvoid:total('avoidRight')/total('avoid'),
     accOthers:(right-total('avoidRight'))/(m-total('avoid')),checks:total('checks'),
     minMargin:Math.min(...values('minMargin')),maxGain:maximum('gainGap'),maxPhase:maximum('phaseGap'),
     maxEdge:maximum('edgeGap'),maxRegister:maximum('registerGap'),maxUndo:maximum('undoGap')})
   }
 }
 save('summary.csv',summary)
 console.table(summary.map(({kind,policy,acc,diffU,diffF,contact,per1000})=>({kind,policy,acc,diffU,diffF,contact,per1000})))
}
if(isMainThread){
 const result=(await Promise.all(Array.from({length:workers},async(_,id)=>{
   const work=new Worker(new URL(import.meta.url),{workerData:id})
   return (await once(work,'message'))[0]
 }))).flat().sort((x,y)=>x.header.h-y.header.h)
 const rows=result.flatMap(r=>r.evidence)
 assert.equal(rows.length,192*worlds.length*policies.length)
 save('teachers.csv',result.map(r=>r.header))
 save('first.csv',result.flatMap(r=>r.trace))
 save('histories.csv.gz',rows)
 exact()
 summarize(rows)
 console.log({elapsed,joined,guarded,diagnostic})
}else parentPort.postMessage(bank.filter(t=>t.h%workers===workerData).map(history))
