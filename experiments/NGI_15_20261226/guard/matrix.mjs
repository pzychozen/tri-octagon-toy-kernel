// Every directed word replacement on occupied receivers. The examiner supplies
// the two words only after both live lessons have been received and retained.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
import {isMainThread,parentPort,Worker,workerData} from 'node:worker_threads'
import {once} from 'node:events'
import {P} from '../../NGI_13_20261226/common.mjs'
import {wait} from '../../NGI_14_20261226/relay/receiver.mjs'
import {read as oldChart} from '../../NGI_14_20261226/guard/guard.mjs'
import {wrap,D} from '../../NGI_08_20261225/reader.mjs'
import {prepare,faces,audit,replace,read,rollback} from './prepare.mjs'
const word=k=>[Math.floor(k/27),Math.floor(k/9)%3,Math.floor(k/3)%3,k%3-1]
const layouts=['inspector','voting'],workers=3
const residue=f=>f.map(a=>a.counter%4)
function study(rank){
 const rows=[]
 for(const layout of layouts)for(let h=rank;h<192;h+=workers){
   const {s:src,g,old,f:live}=prepare(h,layout)
   const actual=read(live)
   rollback(structuredClone(src),g,layout,old)
   for(let t=h;t<81**2;t+=192){
     const i=Math.floor(t/81),j=t%81
     const s=structuredClone(src),f=faces(s)
     assert.deepEqual(read(f),actual)
     let margin=Infinity,angle=Infinity,edge=0,base=0,gain=0,map=0,gap=0
     function grade(w,undo=false){
       const a=undo?rollback(s,g,layout,old):audit(s,g,layout,old)
       assert.deepEqual(read(f),w)
       if(!undo)margin=Math.min(margin,a.margin)
       angle=Math.min(angle,60-Math.abs(wrap(P.angle(f[3])-P.angle(f[1])-w[2]*120*D))/D)
       assert(angle>1e-9)
       edge=Math.max(edge,a.edge);base=Math.max(base,a.base);gain=Math.max(gain,a.gain)
       gap=Math.max(gap,a.gap);map=Math.max(map,a.map)
     }
     const u=word(i),v=word(j),r=residue(f)
     replace(f,u)
     assert.deepEqual(residue(f),r)
     grade(u)
     wait(f,4096)
     grade(u)
     const oldJ=P.J(f[3]),chart=oldChart(s)[0],r1=residue(f)
     const {dc4,dc2,dc6,deg}=replace(f,v)
     assert.deepEqual(residue(f),r1)
     const dJ=Math.abs(P.J(f[3])-oldJ),dChart=+(chart!==oldChart(s)[0])
     grade(v)
     wait(f,4096)
     grade(v)
     grade(v,true)
     rows.push({layout,h,i,j,deg,dc4,dc2,dc6,dJ,dChart,margin,angle,edge,base,gain,map,gap})
   }
 }
 return rows
}
if(!isMainThread)parentPort.postMessage(study(workerData))
else{
 const chunks=await Promise.all(Array.from({length:workers},async(_,workerData)=>{
   const w=new Worker(new URL(import.meta.url),{workerData})
   return (await once(w,'message'))[0]
 }))
 const rows=chunks.flat().sort((a,b)=>layouts.indexOf(a.layout)-layouts.indexOf(b.layout)||a.i-b.i||a.j-b.j)
 const stats=layouts.map(layout=>{
   const r=rows.filter(x=>x.layout===layout),n=r.length,count=f=>r.filter(f).length
   assert(n===81**2&&r.every(({i,j},t)=>81*i+j===t))
   assert.equal(new Set(r.map(x=>x.h)).size,192)
   const min=k=>Math.min(...r.map(x=>x[k])),max=k=>Math.max(...r.map(x=>x[k]))
   return {layout,trials:n,turns:count(x=>x.deg),shift4:count(x=>x.dc4),shift2:count(x=>x.dc2),
     shift6:count(x=>x.dc6),chartChanged:count(x=>x.dChart),JChanged:count(x=>x.dJ>1e-10),
     maxJ:max('dJ'),minGuardDeg:min('margin'),minVoteDeg:min('angle'),
     maxEdge:max('edge'),maxBase:max('base'),maxGain:max('gain'),maxMap:max('map'),maxGap:max('gap')}
 })
 const keys=Object.keys(rows[0]),csv=[keys.join(','),...rows.map(x=>keys.map(k=>x[k]).join(',')),''].join('\n')
 for(const [name,data] of [['matrix.csv.gz',csv],['matrix.json',JSON.stringify(stats,null,2)+'\n']]){
   const path=new URL(name,import.meta.url),z=name.endsWith('.gz')
   if(process.env.GUARD15_WRITE==='1')writeFileSync(path,z?gzipSync(data):data)
   else assert((z?gunzipSync(readFileSync(path)).toString():readFileSync(path,'utf8').replaceAll('\r',''))===data,name)
 }
 console.log(stats)
}
