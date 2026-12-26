// Rebuild event-level utility from the archived NGI 08 fresh CSVs.
import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const old=new URL('../../NGI_08_20261225/evidence/fresh/',import.meta.url)
const out=(file,buf)=>{
 const f=new URL(file,import.meta.url)
 if(process.argv.includes('--check'))assert.equal(buf,readFileSync(f,'utf8'))
 else writeFileSync(f,buf)
}
const csv=(file,rows)=>out(file,[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n')
const expected={
 always:[2239,422,112,0,-6185],ask:[2210,0,0,7586,692.8],
 askValid:[2210,0,0,2743,1661.4],decide:[2212,31,15,1826,1024.8],
 screen:[2211,25,12,1679,1215.2]
}
const totals=[],sources={},table={}
for(const name of [...Object.keys(expected),'learnedMargin']){
 const buf=readFileSync(new URL(name+'.csv',old))
 sources[name]=createHash('sha256').update(buf).digest('hex')
 const [header,...lines]=buf.toString().trim().split(/\r?\n/).map(r=>r.split(','))
 assert.equal(lines.length,8192)
 const data=table[name]=lines.map((r,k)=>{
   assert.equal(r.length,header.length)
   const row=Object.fromEntries(r.map((x,i)=>[header[i],x===''?null:isNaN(x)?x:+x]))
   assert.equal(row.round*1024+row.i,k)
   const mismatch=row.heard!==null&&row.heard!==row.sent
   assert.equal(row.substituted,+mismatch)
   assert.equal(row.asked,+(row.action==='ask'))
   assert.equal(row.writes,+(row.reason==='write'))
   assert.equal(row.valid,+(row.writes&&row.guard&&row.err<1e-9&&row.signs))
   assert.equal(row.wrongWrite,row.writes-row.valid)
   row.status=!row.writes?'hold':!row.valid?'failed':mismatch?'subPassed':'exact'
   row.points=({exact:5,subPassed:-60,failed:-150,hold:0})[row.status]-row.asked
   assert.equal(row.points,Math.round(row.score*5))
   return row
 })
 const count=test=>data.filter(test).length
 const category=t=>count(x=>x.status===t)
 const exact=category('exact'),subPassed=category('subPassed'),failed=category('failed')
 const asks=count(x=>x.asked),utility=data.reduce((v,x)=>v+x.points,0)/5
 assert.equal(subPassed,Math.round((exact+subPassed-30*failed-.20*asks-utility)/13))
 if(name in expected)assert.deepEqual([exact,subPassed,failed,asks,utility],expected[name])
 totals.push({name,n:data.length,exact,subPassed,failed,asks,utility,
   substitutedWrites:count(x=>x.substituted&&x.writes),
   guardOnlyFailure:count(x=>x.writes&&x.signs&&!x.guard),
   wrongSigns:count(x=>x.writes&&!x.signs),newLoss:count(x=>x.newLoss),
   lostCheckpoints:count(x=>x.lost),badHistories:new Set(data.filter(x=>x.wrongWrite).map(x=>x.i)).size,
   holds:category('hold'),intactHolds:count(x=>x.kept),ticks:data.reduce((v,x)=>v+x.ticks,0)})
}
const deltas=[],matrix=[],examples=[]
const tape=JSON.parse(readFileSync(new URL('tape.json',import.meta.url)))
for(const [name,a] of Object.entries({...table,clean:tape.clean.map(x=>({...x,status:x.writes?'exact':'hold'}))})){
 if(name==='askValid')continue
 const baseline=table.askValid
 const counts={},seen=new Set()
 let edits=0,extra=0,missed=0,moreAsk=0,lessAsk=0
 for(const [idx,v] of a.entries()){
   const r=baseline[idx]
   for(const k of ['i','round','j','sent'])assert.equal(r[k],v[k])
   if(name!=='clean')assert.equal(r.heard,v.heard)
   const key=r.status+' '+v.status
   counts[key]=(counts[key]??0)+1
   moreAsk+=+(v.asked>r.asked);lessAsk+=+(v.asked<r.asked)
   if(v.writes!==r.writes){
     edits++;extra+=+v.writes;missed+=+r.writes
     const first=+!seen.has(r.i)
     seen.add(r.i)
     examples.push({name,index:idx,i:r.i,round:r.round,j:r.j,firstDifferentWrite:first,
         sent:r.sent,baseHeard:r.heard,otherHeard:v.heard,baseAsk:r.asked,otherAsk:v.asked,
         base:r.status,other:v.status,baseReason:r.reason,otherReason:v.reason})
   }
 }
 if(name==='ask')assert.equal(edits,0)
 for(const [k,n] of Object.entries(counts)){
   const [base,other]=k.split(' ')
   matrix.push({name,base,other,n})
 }
 deltas.push({name,writeChanges:edits,additionalWrites:extra,forgoneWrites:missed,
   historiesWithChange:seen.size,moreAsk,lessAsk})
}
csv('ledger.csv',totals);csv('deltas.csv',deltas);csv('transitions.csv',matrix);csv('changed-events.csv',examples)
const first=examples.filter(x=>x.name==='decide'&&x.firstDifferentWrite)
assert.equal(first.length,36)
assert(first.every(r=>r.base==='hold'&&r.otherHeard!==null&&r.otherHeard!==r.sent))
assert.equal(first.filter(r=>r.other==='subPassed').length,25)
assert.equal(first.filter(r=>r.other==='failed').length,11)
assert.equal(table.decide.filter(r=>r.lost).length,21)
assert.equal(new Set(table.decide.filter(r=>r.lost).map(r=>r.i)).size,11)
out('inputs.json',JSON.stringify(sources,null,2)+'\n')
console.table(totals);console.table(deltas)
console.table(matrix.filter(r=>r.name==='decide'))
