import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {availableParallelism} from 'node:os'
import {isMainThread,Worker,workerData,parentPort} from 'node:worker_threads'
import {fileURLToPath} from 'node:url'
import {study} from './study.mjs'
import {openings} from './selector.mjs'
import {ci,sum,avg} from '../../NGI_13_20261226/common.mjs'

const bank=JSON.parse(readFileSync(new URL('../guard/bank.json',import.meta.url)))
assert.equal(bank.length,192)
const round=x=>+x.toFixed(6)
const total=(r,key)=>sum(r.map(z=>z[key]))
function table(records){
  const keys=Object.keys(records[0])
  return [keys,...records.map(r=>keys.map(k=>{
    const x=r[k]
    assert(typeof x==='string'||Number.isFinite(x))
    return x
  }))].map(v=>v.join(',')).join('\n')+'\n'
}
function grouped(rows,fn){
  return [...Map.groupBy(rows,fn).values()]
}
function output(name,value){
  const dest=new URL(name,import.meta.url)
  if(process.env.NGI15_SAVE==='1')writeFileSync(dest,value)
  else assert(readFileSync(dest,'utf8').replaceAll('\r','')===value,'Mismatch in '+fileURLToPath(dest))
  console.log(name,value.length)
}
function summary(rows){
  const byPolicy=grouped(rows,z=>z.name+' '+z.kind)
  const reports=[]
  const recovery=[]
  const episodes=[]
  for(const subset of byPolicy){
    const [{name,kind,T}]=subset
    const baseline=rows.filter(z=>z.name===name&&z.kind==='favorite')
    const tendency=rows.filter(z=>z.name===name&&z.kind==='trit')
    const n=subset.length*30*T,score=total(subset,'score')
    const contrast=b=>ci(subset.map((z,i)=>{
      assert.equal(z.h,b[i].h)
      return (z.score-b[i].score)*100/(30*T)
    })).map(round)
    const [diffPP,low,high]=contrast(baseline),[vsTrit,loTrit,hiTrit]=contrast(tendency)
    const ticks=22981+360*T,excess=score-total(baseline,'score')
    reports.push({name,kind,histories:subset.length,n,score,pct:round(score*100/n),excess,diffPP,low,high,
      vsTrit,loTrit,hiTrit,ticks,per1000:round(1000*score/(ticks*subset.length)),
      per1000Undo:round(1000*score/((ticks+4421)*subset.length)),
      holdTests:total(subset,'held'),per1000WithTests:round(1000*score/(ticks*subset.length+
        4096*total(subset,'held')+4421*total(subset,'undo'))),
      ...Object.fromEntries(['right','wrong','abstain','votes','correctVotes','contacts','alarm','maskFaults','wordFaults','undo']
          .map(k=>[k,total(subset,k)])),absScoreDiff:subset[0].difference===null?'':sum(subset.map(r=>Math.abs(r.difference)))})
    if(name==='return'&&subset[0].trace.length){
      // Require a strict majority in the final eight turns of each regime,
      // on the SAME preparation. The cut is a descriptive post-hoc readout.
      const success=subset.map(z=>[1,0,-1].map((d,j)=>
          +(z.trace.slice(24+32*j,32+32*j).filter(t=>t.d===d).length>=5)))
      recovery.push({kind,N:success.length,follow:sum(success.map(q=>q[0])),
        pause:sum(success.map(q=>q[1])),reverse:sum(success.map(q=>q[2])),
        allThree:success.filter(q=>q.every(Boolean)).length})
    }
    const turns=subset.flatMap(r=>r.trace.map(t=>({...t,h:r.h})))
    if(!turns.length)continue
    function phase(t){
      if(name==='switch')return t.offset<0?'repeat':'alternate'
      return t.t<32?'repeat':t.t<64?'iid':'alternate'
    }
    for(const segment of grouped(turns,t=>phase(t))){
      const part=phase(segment[0])
      const groups=[segment]
      if(part!=='repeat')for(let i=0;i<10;i++)groups.push(segment.filter(t=>t.offset===i))
      for(const g of groups){
        episodes.push({name,kind,part,relative:g===segment?'all':g[0].offset,N:g.length,
          follow:g.filter(t=>t.d===1).length,reverse:g.filter(t=>t.d===-1).length,
          abstain:total(g,'neutral'),right:total(g,'right'),score:total(g,'n'),
          pct:round(avg(g.map(t=>t.n))*100/30)})
      }
    }
  }
  const cols=[...new Set(rows.map(z=>z.kind))]
  const detail=grouped(rows,z=>z.name+' '+z.h).map(g=>{
    const [{name,h,T}]=g
    return {name,h,T,...Object.fromEntries(cols.map(kind=>[kind,g.find(z=>z.kind===kind)?.score??'']))}
  })
  const audit={histories:bank.length,opportunities:openings,maxGapRadians:Math.max(...rows.map(z=>z.drift)),
    strictUndos:total(rows,'undo'),heldDoubt:total(rows,'held'),
    maxHoldError:Math.max(...rows.map(z=>z.holdError)),identicalBlindedPairs:4*bank.length,
    scalarChecks:sum(rows.map(z=>['scalarTrit','scalarDoubt'].includes(z.kind)?z.T:0))}
  console.log(audit)
  output('outcomes.csv',table(reports))
  output('phases.csv',table(episodes))
  output('recovery.csv',table(recovery))
  output('histories.csv',table(detail))
  output('audit.json',JSON.stringify(audit,null,2)+'\n')
}
if(isMainThread){
  const count=Math.min(8,Math.max(1,availableParallelism()-1))
  const run=id=>new Promise((resolve,reject)=>{
    const worker=new Worker(new URL(import.meta.url),{workerData:{id,count}})
    worker.once('message',resolve)
    worker.once('error',reject)
    worker.once('exit',code=>{if(code)reject(Error('worker exited '+code))})
  })
  const results=await Promise.all(Array.from({length:count},(_,i)=>run(i)))
  const rows=results.flat().sort((a,b)=>a.h-b.h)
  summary(rows)
}else{
  const {id,count}=workerData
  parentPort.postMessage(bank.filter((_,i)=>i%count===id).flatMap(study))
}
