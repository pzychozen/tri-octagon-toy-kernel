import {designs,feasible} from './study.mjs'
import {Worker} from 'node:worker_threads'
import {once} from 'node:events'
import {readFileSync,writeFileSync} from 'node:fs'
import {scale} from '../NGI_05_20261225/continuous/receiver.mjs'
import assert from 'node:assert/strict'
const dir=process.env.NGI_RESULTS||'results'
async function run(fresh){
  const name=fresh?'fresh':'original',ds=designs(fresh)
  const [fields,...rows]=readFileSync(dir+'/'+name+'/edges.csv','utf8').trim().split('\n').map(s=>s.split(','))
  const out={name,requests:0,accepted:0,refused:0,match:0,wrong:0,worst:0,first:null}
  const worker=new Worker(new URL('sealed.mjs',import.meta.url))
  async function ask(v){
    const p=once(worker,'message')
    worker.postMessage(v)
    return (await p)[0]
  }
  try{
    for(const [i,d] of ds.entries()){
      const {b,inside,group,labels,j,requested}=d
      assert.equal(await ask([b.row,b.bearing,inside,.271+group]),'ready')
      for(const [idx,{k,t}] of b.lessons.entries()){
        const actual=await ask(scale(b.axes[k],t))
        assert.equal(await ask(actual!==Math.sign(t)*labels[k]),idx===3?'edit':'lesson')
      }
      const {accepted,initial,final,ratio}=await ask(j)
      const scores=await ask(b.axes)
      const fit=feasible(b.axes,requested)
      const error=Math.max(...initial.map((g,k)=>Math.abs(g*(accepted&&k===j?-1:1)-final[k])))
      out.worst=Math.max(out.worst,error)
      out.requests++
      out[accepted?'accepted':'refused']++
      const match=Number(accepted)===+rows[i][fields.indexOf('accepted')]&&ratio===+rows[i][fields.indexOf('r')]
      out.match+=+match
      if(!match||fit!==accepted||error>=1e-9||scores.some((o,k)=>o.response!==(accepted?requested:labels)[k])){
        out.wrong++
        out.first??={i,accepted,fit,error,scores}
      }
    }
  }finally{await worker.terminate()}
  return out
}
const report=await Promise.all([run(false),run(true)])
writeFileSync(dir+'/blind.json',JSON.stringify(report,null,2)+'\n')
console.log(report)
assert(report.every(x=>x.wrong===0&&x.requests===1024))
