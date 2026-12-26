import {readFileSync,writeFileSync} from 'node:fs'
import {settings} from './policies.mjs'
import assert from 'node:assert/strict'
const slurp=path=>readFileSync(path,'utf8')
const csv=file=>{
  const [fields,...rows]=slurp(file).trim().split(/\r?\n/).map(r=>r.split(','))
  return rows.map(r=>Object.fromEntries(fields.map((k,i)=>[k,r[i]===''?null:isNaN(+r[i])?r[i]:+r[i]])))
}
const write=(path,rows)=>writeFileSync(path,[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n')
const all=[],series=[],repairs=[]
for(const [n,bank] of ['original','fresh'].entries()){
  const dir='evidence/'+bank+'/'
  const read=key=>csv(dir+key+'.csv')
  const same=(a,b,cols)=>{
    const x=read(a),y=read(b)
    assert.equal(x.length,y.length)
    for(const [i,r] of x.entries())for(const k of cols)assert.equal(r[k],y[i][k],[a,b,i,k].join('/'))
  }
  const select=['accepted','j','group','code','round','strict','signs']
  for(const [a,b] of [['mapped','clean'],['held','registered'],['spring','eight'],['spring','timingGuard'],
    ['springTight','correctedTime'],['springMixed','correctedSeries'],['repairRandom','reference'],['spring','full']])same(a,b,select)
  for(const [name,p] of Object.entries(settings)){
    const r=read(name)
    const {summary:s}=JSON.parse(slurp(dir+name+'.json'))
    assert.equal(r.length,s.total.n)
    assert.equal(s.first.n+s.trainingRejected,1024)
    const f=s.first,t=s.total
    assert.equal(t.n,t.accepted+t.refused)
    const table={bank,name,rejected:s.trainingRejected,...f}
    for(const k of ['n','accepted','strict','preserved','guard5','laterLost','newLoss','undone','maxError','ticks'])table['all_'+k]=t[k]
    table.complete=s.full
    all.push(table)
    if(p.cap)assert(f.peakAspect<=p.cap+1e-8)
    if(p.monitor){
      const b=r.filter(x=>x.round===1)
      const mx=Math.max(...b.map(x=>Math.abs(x.estimate-x.trueSlip)))
      const alerts=b.filter(x=>x.alert).length
      if(name!=='alias')assert(mx<1e-9)
      repairs.push({bank,name,n:b.length,alerts,maxAngleError:mx,undo:t.undone})
    }
    if(p.rounds){
      assert.equal(r.length,p.rounds*1024)
      const e=Array(1024).fill(0)
      for(const [i,x] of r.entries()){
        assert(x.round===Math.floor(i/1024))
        assert(x.strict||x.preserved)
        if(p.guard&&x.accepted)assert(x.guard5)
        e[i%1024]+=x.err
      }
      assert(Math.max(...e)<1e-9)
      series.push({bank,name,requests:t.n,writes:t.strict,refusals:t.refused,protectedLost:t.laterLost,
        errorSumBound:Math.max(...e),ticks:t.ticks,completed:s.full})
    }
    if(['clean','spring12'].includes(name)){
      assert.equal(f.strict,512)
      assert.equal(f.preserved,512)
      assert.equal(t.undone,512)
    }
    if(['spring','springTight','springHalf','correctedTime','springCheck','spring12','repairRandom'].includes(name)){
      assert.equal(f.accepted,f.strict)
      assert.equal(f.refused,f.preserved)
      if(p.guard)assert.equal(f.accepted,f.guard5)
    }
    if(['blocked','gain','springShift'].includes(name))assert.equal(f.frame,1024)
    if(['springM','springW','springError'].includes(name))assert.equal(f.parity,1024)
  }
}
write('summary.csv',all)
write('sequences.csv',series)
write('repairs.csv',repairs)
console.log(all.length+' conditions across both banks. Verified counts, guard, blocked, alarm and matched contrasts.')
console.table(series);console.table(repairs)
