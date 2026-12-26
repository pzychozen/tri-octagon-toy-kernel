import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import {measure} from './guard.mjs'
const threads=3
function evidence(rows,name){
  const keys=Object.keys(rows[0])
  const content=[keys.join(','),...rows.map(v=>keys.map(k=>v[k]).join(',')),''].join('\n')
  const p=new URL(name,import.meta.url),zip=name.endsWith('.gz')
  if(process.env.GUARD14_WRITE==='1')writeFileSync(p,zip?gzipSync(content):content)
  else {
    const original=readFileSync(p)
    assert.equal((zip?gunzipSync(original):original).toString('utf8').replaceAll('\r','')===content,true,name)
  }
}
if(!isMainThread){
  const rows=[]
  for(let i=workerData;i<192;i+=threads)rows.push(...measure(i))
  parentPort.postMessage(rows)
}else{
  const rows=(await Promise.all(Array.from({length:threads},async(_,i)=>{
    const w=new Worker(new URL(import.meta.url),{workerData:i})
    return (await once(w,'message'))[0]
  }))).flat().sort((a,b)=>a.h-b.h)
  const summary=[]
  for(const layout of ['inspector','voting'])for(const arm of ['phase','counter','agree','joint','twoCounters','checked','twoPhase']){
    const group=rows.filter(r=>r.layout===layout&&r.arm===arm)
    const all=k=>group.map(r=>r[k]),total=k=>all(k).reduce((a,b)=>a+b,0),low=k=>Math.min(...all(k)),peak=k=>Math.max(...all(k))
    const double=arm==='joint'||arm==='twoCounters'||arm==='checked'||arm==='twoPhase'
    const moves=new Set(group.map(r=>arm==='joint'?[r.firstP,r.firstC,r.p,r.c].join(''):arm==='twoPhase'?[r.firstP,r.firstI,r.p,r.i].join(''):[r.firstC,r.firstV,r.c,r.v].join('')))
    if(double)assert.equal(moves.size,81)
    assert.equal(group.length,192*(double?9:1))
    summary.push({layout,arm,n:group.length,fixtures:new Set(all('index')).size,transitions:double?moves.size:'',signs:total('signs'),
      safe5:total('safe5'),minDeg:low('minDeg'),width:total('wordOK'),maxEdge:peak('edge'),maxGain:peak('gain'),
      maxAux:peak('aux'),maxBase:peak('base'),maxMap:peak('map'),maxUndoGain:peak('rollback'),
      maxUndoIdentity:peak('originalMap'),undoIdentity:all('originalMap').filter(x=>x<1e-9).length,
      turns:group.reduce((n,r)=>n+(r.deg!==0)+(r.firstDeg!==0),0),Jchanges:total('Jchanges'),turns1:group.reduce((n,r)=>n+(r.deg1!==0)+(r.firstDeg1!==0),0),J1changes:total('innerJ'),minRoom:low('phaseRoom')})
  }
  evidence(rows,'audit.csv.gz');evidence(summary,'summary.csv')
  console.table(summary.map(({layout,arm,n,transitions,signs,safe5,width,undoIdentity,Jchanges})=>({layout,arm,n,transitions,signs,safe5,width,undoIdentity,Jchanges})))
}
