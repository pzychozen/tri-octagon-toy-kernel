// Independent accounting on logged events. The participant never imports it.
import {readFileSync,writeFileSync,readdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {tests} from './bank.mjs'
const read=s=>readFileSync('evidence/'+s,'utf8')
function data(stem){
 const [fields,...rows]=read(stem+'.csv').trimEnd().split(/\r?\n/).map(l=>l.split(','))
 assert(fields.includes('badSense'))
 return rows.map(r=>{
  assert.equal(fields.length,r.length)
  return Object.fromEntries(fields.map((k,i)=>[k,r[i]!==''&&Number.isFinite(+r[i])?+r[i]:r[i]]))
 })
}
function write(name,table){
 const lines=[Object.keys(table[0]),...table.map(x=>Object.values(x))]
 writeFileSync(name+'.csv',lines.map(r=>r.join(',')).join('\n')+'\n')
}
const top=[],groups=[],mix=[],control=[],risk=[]
const count=(rows,key)=>rows.reduce((s,r)=>s+(r[key]||0),0)
function audit(rows,S){
 assert.equal(S.n,rows.length)
 for(const k of ['possible','substituted','passed','writes','valid','wrongWrite','kept','lost','newLoss',
   'guard','fired','repaired','wrongRepair','missed','examined','undone','asked','ticks','score'])
  assert(Math.abs(S[k]-count(rows,k))<1e-6,k)
 assert.equal(S.writes,S.valid+S.wrongWrite)
 assert.equal(S.fired,S.repaired+S.wrongRepair)
 assert.equal(S.trust+S.keep+S.ask,S.n)
 assert.equal(S.asked,S.ask)
 assert.equal(S.falseGrants,rows.filter(r=>r.ack===1&&r.substituted).length)
 assert.equal(new Set(rows.map(r=>r.i+'@'+r.round)).size,rows.length)
 for(const r of rows){
  if(r.valid)assert(r.signs&&r.err<1e-9&&(r.task==='undo'||(r.guard&&r.aspect<9.000001)))
  if(r.task==='write'&&!r.writes&&r.kept)assert(r.err<1e-9)
  if(r.substituted)assert(r.sent!==r.heard&&r.heard!=='')
 }
}
let total=0
for(const bank of ['original','fresh']){
 const base=data(bank+'/clean')
 const names=Object.keys(tests).flatMap(n=>tests[n].dev?(bank==='original'?[0,1,2,3].map(b=>n+b):[]):
   bank==='original'&&tests[n].tasks.length===8?[]:[n]).sort()
 assert.deepEqual(readdirSync('evidence/'+bank).filter(f=>f.endsWith('.csv')).sort(),names.map(x=>x+'.csv').sort())
 for(const name of names){
  const path=bank+'/'+name,{cfg,summary}=JSON.parse(read(path+'.json')),all=data(path)
  const first=all.filter(x=>!x.round),later=all.filter(x=>x.round)
  total+=all.length
  assert.equal(first.length,1024)
  assert.equal(later.length,(cfg.tasks.length-1)*(cfg.onlyFirst?summary.first.writes:1024))
  for(const [stage,rows] of Object.entries({all,first,later})){
   const s=summary[stage]
   audit(rows,s)
   if(!rows.length)continue
   const line={bank,name,stage,...s,avgTicks:+(s.ticks/s.n).toFixed(3),
     substitutedWrites:rows.filter(r=>r.substituted&&r.writes).length,
     substitutedMoves:rows.filter(r=>r.substituted&&r.fired).length,
     wrongSigns:rows.filter(r=>r.writes&&!r.signs).length,
     lostHistories:new Set(rows.filter(r=>r.lost).map(r=>r.i)).size,
     permits:count(rows,'permission'),analogRead:rows.filter(r=>r.receivedK!=='').length,
     kOutside:count(rows,'kOutside'),badSense:count(rows,'badSense'),
     changedFirst:stage==='first'&&cfg.tasks[0]==='write'?rows.filter(r=>r.writes!==base[r.i].writes).length:'',
     changedWithSubstitution:stage==='first'&&cfg.tasks[0]==='write'?rows.filter(r=>r.substituted&&r.writes!==base[r.i].writes).length:''}
   if(stage==='all'){
    top.push(line)
    if(cfg.tasks.length===8)mix.push(line)
   }else groups.push(line)
  }
  if(['pilot','center','fixed255','ping255'].includes(name)){
    assert.equal(summary.first.valid,bank==='original'?438:414)
    assert.equal(summary.first.valid,summary.later.repaired)
    assert.equal(summary.first.valid,summary.later.undone)
  }
  if(name==='clean'){
    assert.equal(summary.first.kept+summary.first.valid,1024)
    // Grader-only re-labelling under two conflicting teacher intentions.
    const accepted=first.filter(r=>r.valid).length
    control.push({bank,identicalPairs:accepted,changeCorrect:accepted,keepCorrect:0,correctAcrossBoth:accepted,total:2*accepted})
  }
  if(['decide','screen','simple','askValid','always'].includes(name)){
   for(const [key,rs] of Object.entries(Object.groupBy(all,r=>r.key))){
    risk.push({name,key,n:rs.length,asked:count(rs,'asked'),substituted:count(rs,'substituted'),writes:count(rs,'writes'),
       valid:count(rs,'valid'),wrongWrite:count(rs,'wrongWrite'),newLoss:count(rs,'newLoss'),
       substitutedWrites:rs.filter(r=>r.writes&&r.substituted).length})
   }
  }
 }
}
assert.equal(read('fresh/decide.csv'),read('fresh/scalar.csv'))
for(const [a,b] of [['ask','askValid'],['learnedMargin','screen']]){
 const x=data('fresh/'+a),y=data('fresh/'+b)
 assert.equal(x.length,y.length)
 for(const [i,r] of x.entries())for(const key of ['i','round','heard','writes','valid','lost','wrongWrite'])assert.equal(r[key],y[i][key])
}
write('summary',top);write('by-stage',groups);write('decisions',mix);write('risk',risk);write('teacher-control',control)
console.log(top.length,'conditions,',total,'requests including calibration and repeated checkpoints,',groups.length,'stage rows')
console.table(mix.map(({name,writes,valid,wrongWrite,substitutedWrites,newLoss,lost,ask,avgTicks,score})=>({name,writes,valid,wrongWrite,substitutedWrites,newLoss,lost,ask,avgTicks,score})))
