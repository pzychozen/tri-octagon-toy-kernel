import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync} from 'node:zlib'
import {Worker,isMainThread,workerData,parentPort} from 'node:worker_threads'
import {once} from 'node:events'
import assert from 'node:assert/strict'
import {episode,heading,initial} from './episode.mjs'
import {frame,receive} from './clock.mjs'
const {PI,max,min,abs}=Math,DEG=180/PI,parts=3
const modes=[
  {name:'strong',clean:true,q:.95,n:32},
  {name:'weak',clean:true,q:.70,n:32},
  {name:'ongoing',clean:true,flow:true,n:24},
  {name:'priorPacket',legacy:true,q:.70,n:32},
  {name:'priorPacketFlow',legacy:true,flow:true,n:12},
  {name:'noTolerance',raw:true,q:.95,n:12},
  {name:'rounded10',bits:10,q:.70,n:12},
  {name:'plus5',slip:5,q:.70,n:12},
  {name:'minus5',slip:-5,q:.95,n:12}
]
const jobs=modes.flatMap(m=>Array.from({length:m.n},(_,h)=>({h,m})))
function save(file,data){
  const buf=Buffer.from(data)
  if(process.env.GUARD11_VERIFY)assert(buf.equals(readFileSync(file)),file)
  else writeFileSync(file,buf)
}
const names=heading.split(',')
function fields(line){
 const items=line.split(',')
 return Object.fromEntries(names.map((k,i)=>[k,i===0?items[i]:items[i]===''?null:+items[i]]))
}
function aggregate(rows){
  const all={histories:rows.length}
  for(const k in rows[0].m){
    const a=rows.map(r=>r.m[k])
    all[k]=k.startsWith('max')?max(...a):k.startsWith('min')?min(...a):a.reduce((x,y)=>x+y)
  }
  const b=rows.filter(r=>r.rows.length===97).map(r=>fields(r.rows.at(-1)))
  if(b.length)all.B={paid:b.filter(t=>t.paid).length,invited:b.filter(t=>t.invite).length,
      lostDefault:b.filter(t=>t.liveDefault!==t.scalarDefault).length,wrongRoute:b.filter(t=>t.scalarRoute!==t.route).length,
      late:b.filter(t=>!t.y).length,error:b.filter(t=>!t.tie&&!t.y).length,
      meanThetaDegrees:DEG*b.reduce((s,t)=>s+t.theta,0)/b.length}
  for(const r of rows)for(const [key,e] of Object.entries(r.first))all['first_'+key]??=fields(e.join(','))
  return all
}
// An exact-dyadic stress witness, found by matching two 21-bit sequences.
// It is a separate arithmetic probe, not a frequency estimate.
function nearZero(){
  const signs=[200371,359884].flatMap(v=>Array.from({length:21},(_,j)=>(v>>j)&1?1:-1))
  let p=0n,d=1n
  for(const b of signs){p=7n*p+BigInt(b)*d;d*=8n}
  assert(p<0n&&-p*1000000000000n<d)
  const score=Number(p)/Number(d),tol=receive(frame(score,true)),strict=receive(frame(score,true,false,0))
  assert.equal(tol.dir,1);assert.equal(strict.dir,-1)
  return {evidence:signs.map(v=>v>0?'+':'-').join(''),p:String(p),d:String(d),score,tolerant:tol.dir,strict:strict.dir}
}
if(isMainThread){
  const src=Array.from({length:624},(_,word)=>receive(word))
  for(const [word,msg] of src.entries()){
    const sample=msg.dir===-1&&msg.x===0?initial().x:msg.x
    assert.equal(frame(sample,msg.ask),word)
  }
  for(const x of [-1,-.2,-.03,-1/310,-.00001,-1.01e-12,-1e-12,-6e-16,0,.00001,.13,.999,1])for(const a of [true,false]){
    const p=receive(frame(x,a))
    assert(p.ask===a&&p.dir===(x< -1e-12?-1:1)&&abs(p.x-x)<=1/310+1e-12)
  }
  assert.throws(()=>receive(624))
  const result=(await Promise.all(Array.from({length:parts},async(_,id)=>{
    const w=new Worker(new URL(import.meta.url),{workerData:id})
    return (await once(w,'message'))[0]
  }))).flat().sort((a,b)=>a.job-b.job)
  const scenarios=Object.fromEntries(modes.map(({name})=>[name,aggregate(result.filter(r=>r.name===name))]))
  const clean=aggregate(result.filter(r=>modes.find(m=>m.name===r.name).clean))
  const paired=Array.from({length:32},(_,h)=>{
    const pick=mode=>fields(result.find(r=>r.name===mode&&r.h===h).rows.at(-1))
    const A=pick('strong'),B=pick('weak'),L=pick('priorPacket')
    for(const k of ['advice','probe','word','invite','scalarX','scalarN','liveDefault'])assert.equal(A[k],B[k])
    assert.equal(A.word,623)
    assert.equal(B.paid,L.paid);assert.equal(B.theta,L.theta)
    return {h,prior:B.scalarX,advice:B.advice,probe:B.probe,word:B.word,legacyWord:L.word,
      strongDeg:A.theta*DEG,weakDeg:B.theta*DEG,strongPaid:A.paid,weakPaid:B.paid,strongRoute:A.route,weakRoute:B.route,
      legacyRoute:L.route,weakDefault:B.liveDefault,legacyDefault:L.liveDefault}
  })
  const transfer={both:0,strongOnly:0,weakOnly:0,neither:0}
  for(const r of paired)transfer[r.strongPaid?r.weakPaid?'both':'strongOnly':r.weakPaid?'weakOnly':'neither']++
  assert(transfer.strongOnly>0)
  const cert={modes,clean,scenarios,transfer,nearZero:nearZero()}
  save('summary.json',JSON.stringify(cert,null,2)+'\n')
  save('histories.json',JSON.stringify(result.map(({rows,first,...rest})=>rest))+'\n')
  save('events.csv.gz',gzipSync([heading,...result.flatMap(r=>r.rows),''].join('\n')))
  save('transfer.csv',[Object.keys(paired[0]).join(','),...paired.map(r=>Object.values(r).join(',')),''].join('\n'))
  console.log(process.env.GUARD11_VERIFY?'Matched':'Recorded',clean,transfer)
  for(const [name,s] of Object.entries(scenarios))
    console.log(name,s.visits,s.paid,s.mistakes,s.defects,s.payDiff,s.routeDiff,s.calDiff,s.undo,s.B)
}else{
  const rows=[]
  for(let i=workerData;i<jobs.length;i+=parts){
    const {h,m}=jobs[i];rows.push({job:i,...episode(h,m)})
  }
  parentPort.postMessage(rows)
}
