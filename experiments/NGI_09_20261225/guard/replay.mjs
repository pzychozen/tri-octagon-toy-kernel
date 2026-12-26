// All overrides are in-memory in this process. Only the outputs live here.
// NGI 05 interprets argv[2] as an optional checkout. Consume local flags first.
const checking=process.argv.splice(2).includes('--check')
const {tests,request}=await import('../../NGI_08_20261225/bank.mjs')
import {readFileSync,writeFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const old=new URL('../../NGI_08_20261225/evidence/fresh/',import.meta.url)
const folder=new URL('./replay/',import.meta.url)
process.env.NGI_OUT=fileURLToPath(folder)
process.env.NGI_WORKERS='2'
process.env.NGI_RUN='askValid,cleanGuard'
tests.cleanGuard={...tests.askValid,mode:'clean'}
for(let r=0;r<8;r++)for(let i=0;i<1024;i++){
  const get=cfg=>request(cfg,{j:i%2},i,'fresh',r,0)
  const a=get(tests.askValid),b=get(tests.cleanGuard)
  for(const k of ['offset','direction','seed'])assert.equal(a.plant.forward[k],b.plant.forward[k])
  delete a.plant.forward;delete b.plant.forward
  assert.deepEqual(a,b)
}
await import('../../NGI_08_20261225/grade.mjs')
for(const ext of ['csv','json']){
 const f='askValid.'+ext
 assert(readFileSync(new URL(f,old)).equals(readFileSync(new URL('fresh/'+f,folder))),f)
}
const fields='i round j sent heard ack echo asked writes valid kept lost guard ticks reason substituted possible'.split(' ')
function read(stem){
 const file=readFileSync(new URL('fresh/'+stem+'.csv',folder),'utf8')
 const [header,...lines]=file.trim().split(/\r?\n/).map(r=>r.split(','))
 assert.equal(lines.length,8192)
 return lines.map((line,k)=>{
  assert.equal(line.length,header.length)
  const row=Object.fromEntries(fields.map(name=>{
    const s=line[header.indexOf(name)]
    assert(s!==undefined)
    return [name,s===''?null:name==='reason'?s:+s]
  }))
  assert.equal(row.round*1024+row.i,k)
  assert.equal(row.guard,row.valid)
  assert.equal(row.writes,row.valid)
  assert.equal(row.writes+row.kept,1)
  assert.equal(row.lost,0)
  assert.equal(row.substituted,+(row.heard!==null&&row.heard!==row.sent))
  assert.equal(row.ticks,150+175*row.asked)
  assert.equal(row.writes,+(row.ack===1))
  assert.equal(row.substituted*row.writes,0)
  assert(['write','unreadable','geometry','unconfirmed'].includes(row.reason))
  assert.equal(row.asked,+['write','unconfirmed'].includes(row.reason))
  row.canPlan=row.reason==='unreadable'?null:row.asked
  return row
 })
}
const clean=read('cleanGuard'),faulty=read('askValid')
for(const [k,a] of clean.entries()){
 for(const key of ['i','round','j','sent'])assert.equal(a[key],faulty[k][key])
 assert.equal(a.heard,a.sent)
 assert.equal(a.asked,a.writes)
}
const tape={clean,faulty}
for(const [name,events] of Object.entries(tape)){
 const count=x=>events.reduce((n,r)=>n+(r[x]||0),0)
 const stats=Object.fromEntries(['asked','writes','guard','kept','lost','substituted','ticks','possible'].map(k=>[k,count(k)]))
 console.log(name,stats,Object.fromEntries(Object.entries(Object.groupBy(events,r=>r.reason)).map(([k,r])=>[k,r.length])))
}
const bytes=Buffer.from(JSON.stringify(tape)+'\n')
const file=new URL('./tape.json',import.meta.url)
if(checking)assert(bytes.equals(readFileSync(file)))
else writeFileSync(file,bytes)
console.log('Tape SHA256',createHash('sha256').update(bytes).digest('hex'))
