// External evaluator, with full access to withheld directions and history.
// Decisions have already been frozen. No part of this check trains a learner.
import {methods,designs} from './study.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const dir=process.env.NGI_RESULTS||'results'
const json=path=>JSON.parse(readFileSync(path,'utf8'))
const csv=p=>{
  const [keys,...records]=readFileSync(p,'utf8').trim().split(/\r?\n/).map(x=>x.split(','))
  return records.map(r=>Object.fromEntries(keys.map((k,i)=>[k,isNaN(+r[i])?r[i]:+r[i]])))
}
function write(name,rows){
  const header=Object.keys(rows[0])
  writeFileSync(dir+'/'+name+'.csv',[header,...rows.map(r=>header.map(k=>r[k]))].map(r=>r.join(',')).join('\n')+'\n')
}
const all=[],checks=[],basis=csv('bounds/frontier.csv')
for(const bank of ['original','fresh']){
  const data={},ds=designs(bank==='fresh'),path=dir+'/'+bank+'/'
  const get=(m,k)=>json(path+m+'.json').examples[k]
  for(const [m,policy] of Object.entries(methods)){
    const r=data[m]=csv(path+m+'.csv')
    assert(r.length===1024,m)
    const summary=json(path+m+'.json').report
    const a=r.filter(t=>t.accepted)
    const sum=(k,rows=r)=>rows.reduce((v,t)=>v+t[k],0)
    for(const [i,t] of r.entries()){
      assert.equal(ds[i].group,t.group)
      assert.equal(ds[i].code,t.code)
      assert.equal(ds[i].j,t.j)
      assert.equal(t.accepted+t.refused,t.tried)
      assert.equal(t.refusedIntact,t.refused)
      assert(t.ratio<=(policy.cap??Infinity)+1e-8)
      assert(t.hit<=t.feasible&&t.hit<=t.pair)
      if(!policy.flip&&!policy.train&&!policy.write&&!['basic','basic9','fallback','shuffle'].includes(m)){
        assert(t.accepted===t.hit&&!t.newDamage&&!t.preFail&&!t.lessonReject,m)
        if(policy.guard)assert.equal(t.hit,t.safe5)
      }
      if(policy.again){
        assert.equal(t.secondN,t.accepted)
        assert.equal(t.secondAccept,t.secondSuccess)
        assert.equal(t.secondIntact+t.secondSuccess,t.accepted)
        assert(t.secondSuccess<=t.secondPossible&&!t.secondDamage)
        if(!policy.cap)assert.equal(t.secondSuccess,t.secondPossible)
      }
    }
    const log={bank,method:m}
    for(const k of ['feasible','tried','accepted','refused','hit','falseAccept','deniedFeasible','damaged','newDamage',
      'signs','safe5','pair','allGains','preFail','lessonReject','boundary','secondN','secondPossible','secondAccept',
      'secondSuccess','secondDamage','secondIntact']){
      log[k]=sum(k)
      assert.equal(log[k],summary[k])
    }
    log.badBits=sum('corrupt')
    log.badEpisodes=r.filter(t=>t.corrupt).length
    log.wrongProtectedAccepted=sum('damaged',a)
    log.primaryOnlyLosses=a.filter(t=>!t.signs&&!t.damaged).length
    log.noPriorErrorDamage=a.filter(t=>!t.preFail&&t.newDamage).length
    log.preFailedAccepted=a.filter(t=>t.preFail).length
    log.preFailedTried=r.filter(t=>t.tried&&t.preFail).length
    log.feasibleNewDamage=r.filter(t=>t.feasible&&t.newDamage).length
    for(const k of ['old1','later1','old5','later5'])log[k+'Accepted']=sum(k,a)
    for(const k of ['max_ratio','p95','max_pairError','max_rawError','max_powerError','max_laterMovement',
      'max_extentDrift','holdWorst','max_waitDrift'])log[k]=summary[k]
    all.push(log)
  }
  for(const [a,b] of [['edges','numbers'],['edges','width'],['edges','inferred'],['edges','replay'],['edges','bridge'],
    ['cap9','numeric9'],['flex3','numeric3both'],['cap9guard','numeric9guard'],['trainFlag','numericTrain'],
    ['turnNoise','numericWrite'],['feedback','numericFeedback'],['basic','basic9'],['basic','fallback'],
    ['cap3','sign'],['cap9','secondSame'],['cap9','secondOther'],['flex9','twoAngles']]){
    let diff=0
    for(const [i,x] of data[a].entries()){
      const y=data[b][i]
      for(const k of ['hit','accepted','damaged','newDamage','lessonReject','preFail','signs','feasible','safe5'])
        assert.equal(x[k],y[k],[bank,i,a,b,k].join(' '))
      diff=Math.max(diff,Math.abs(x.r-y.r)/Math.max(1,Math.abs(x.r)))
    }
    assert(diff<1e-9)
    checks.push({bank,a,b,rows:ds.length,ratioError:diff})
  }
  assert(data.edges.every(t=>t.feasible===t.hit))
  assert(data.secure.every(t=>!t.accepted||t.signs))
  assert(data.sign.every((t,i)=>t.hit===data.basic[i].hit))
  if(bank==='original'){
    for(const [guard,arms] of [['plain',['edges','cap3','flex3','cap9','flex9']],['all5',['guard','cap3guard','flex3guard','cap9guard','flex9guard']]]){
      const ref=basis.filter(x=>x.guard===guard)
      assert.equal(ref.length,1024)
      for(const [i,t] of ref.entries())for(const [n,arm] of arms.entries()){
        const k=['feasible','sup3','any3','sup9','any9'][n],o=data[arm][i]
        assert.deepEqual([o.group,o.code,o.j],[t.group,t.code,+(t.edit==='Y')])
        assert.equal(o.hit,t[k],[i,k,arm].join(' '))
      }
    }
    const tr=get('cap9','adjust')
    assert.equal(tr.code,7)
    assert(Math.abs(tr.action.r-.21607248)<1e-8)
  }
}
const blind=json(dir+'/blind.json')
assert(blind.every(b=>b.wrong===0&&b.match===1024))
write('summary',all)
write('comparisons',checks)
console.log('Verified',all.length,'arms and banks,',checks.length,'matched comparisons, 10240 independent cap/guard outcomes.')
console.log('Largest scaled ratio difference', Math.max(...checks.map(x=>x.ratioError)))
