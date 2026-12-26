import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {Worker,isMainThread,workerData,parentPort} from 'node:worker_threads'
import {once} from 'node:events'
import {trial,modes} from './study.mjs'
const source=new URL('../teachers.csv',import.meta.url)
const [head,...lines]=readFileSync(source,'utf8').trim().split(/\r?\n/)
const names=head.split(',')
const rows=lines.map(line=>Object.fromEntries(line.split(',').map((x,i)=>[names[i],+x])))
assert.equal(rows.length,192)
const n=3
const mean=a=>a.reduce((q,v)=>q+v,0)/a.length
const count=(rows,k)=>rows.reduce((q,r)=>q+r[k],0)
function save(file,results){
 const keys=Object.keys(results[0])
 const content=[keys.join(','),...results.map(row=>keys.map(k=>row[k]).join(',')),''].join('\n')
 const f=new URL(file+'.csv',import.meta.url)
 if(process.env.GUARD13_WRITE==='1')writeFileSync(f,content)
 else assert.equal(readFileSync(f,'utf8').replaceAll('\r','')===content,true,'evidence diff '+file)
}
if(isMainThread){
 const all=(await Promise.all(Array.from({length:n},async(_,j)=>{
  const w=new Worker(new URL(import.meta.url),{workerData:j})
  return (await once(w,'message'))[0]
 }))).flat().sort((a,b)=>a.h-b.h)
 const totals=modes.map(m=>{
   const g=all.filter(r=>r.mode===m.name)
   const v=k=>g.map(x=>x[k]),sum=k=>count(g,k)
   const max=k=>Math.max(...v(k)),min=k=>Math.min(...v(k))
   return {mode:m.name,n:g.length,fixtures:new Set(v('index')).size,
    peak:max('peak'),cutoff:max('cutoff'),shellHold:max('shellHold'),avgCopy:mean(v('initialError')),maxDrift:max('drift'),rms:Math.sqrt(mean(v('drift').map(x=>x*x))),
    theory:Math.sqrt(mean(v('predicted'))),newWinner:sum('newWinner'),preferenceFlip:sum('preferenceFlip'),secondaryOK:sum('secondaryOK'),
    immediate:mean(v('immediate')),held:mean(v('held')),
    pre:sum('pre_intact'),written:sum('write_intact'),signs:sum('hold_signOK'),safe5:sum('hold_marginOK'),width:sum('hold_width'),
    minMargin:min('hold_margin'),maxGuardGap:max('hold_phaseGap'),maxAuxGap:max('hold_registerGap'),maxGainGap:max('hold_gainGap'),
    maxEdgeGap:max('hold_edgeGap'),retained:sum('hold_intact'),accepted:sum('accepted'),rollbackSigns:sum('undo_signOK'),rollback:sum('undo'),maxRollbackGainGap:max('undo_gainGap'),maxPostDrift:max('finalDrift')}
 })
 save('audit',all);save('summary',totals)
 console.table(totals.map(({mode,rms,theory,newWinner,preferenceFlip,secondaryOK,signs,safe5,retained,accepted,rollback})=>({mode,rms,theory,newWinner,preferenceFlip,secondaryOK,signs,safe5,retained,accepted,rollback})))
 console.log('Verified',all.length,'rows in',modes.length,'conditions')
}else{
 parentPort.postMessage(rows.filter((_,i)=>i%n===workerData).flatMap(trial))
}
