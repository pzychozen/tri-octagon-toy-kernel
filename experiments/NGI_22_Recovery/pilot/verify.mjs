// Cross-check the pilot CSVs without regenerating or editing them.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
function rows(name){
 const [head,...lines]=readFileSync(new URL(name+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
 const keys=head.split(',')
 return lines.map(line=>{
    const tokens=line.split(',')
    assert.equal(tokens.length,keys.length)
    return Object.fromEntries(keys.map((k,i)=>[k,k==='style'||k==='trial'?tokens[i]:Number(tokens[i])]))
 })
}
const summary=rows('results'),all=rows('per-seed'),risk=rows('coverage')
const sum=(rs,k)=>rs.reduce((s,r)=>s+r[k],0)
assert.equal(summary.length,36)
assert.equal(all.length,256*12)
assert.equal(risk.length,256*5)
const seeds=[15100,25100].flatMap(lo=>Array.from({length:128},(_,i)=>lo+i))
const expected={
 iid:[[12279,37603],[49824,55509],[15083,17906]],
 one:[[73,170],[150,252],[29,82]],
 burst:[[14691,37311],[49823,55225],[15163,17914]],
 upper:[[0,81897],[71789,92775],[1063,10878]]
}
for(const [style,pairs] of Object.entries(expected))for(const [n,trial] of ['drop','unread','extra'].entries()){
 const runs=all.filter(x=>x.style===style&&x.trial===trial)
 assert.deepEqual(runs.map(x=>x.seed),seeds)
 for(const r of runs){
   assert.equal(r.wrong+r.alarmWrong,0)
   assert.equal(r.at15+r.unknown,r.seen)
   assert.equal(r.found,r.found30)
   assert(r.found<=r.affected)
   assert(r.at0<=r.at2&&r.at2<=r.at4&&r.at4<=r.at8&&r.at8<=r.at15)
   assert.equal(r.found,Array.from({length:31},(_,i)=>r['w'+i]).reduce((a,b)=>a+b,0))
 }
 for(const seed of [0,15100,25100]){
    const total=summary.find(x=>x.style===style&&x.trial===trial&&x.seed===seed)
    const subset=seed?runs.filter(x=>x.seed>=seed&&x.seed<seed+128):runs
    for(const k of Object.keys(total).slice(3))assert.equal(total[k],sum(subset,k))
    if(!seed)assert.deepEqual([total.found,total.affected],pairs[n])
 }
}
const row=(style,trial)=>summary.find(x=>x.seed===0&&x.style===style&&x.trial===trial)
const iid=row('iid','drop')
assert.deepEqual([iid.seen,iid.pairs,iid.two,iid.unknown,iid.twoMiss,iid.w17],[165335,71665,91463,49553,2503,7953])
assert.deepEqual([row('upper','drop').seen,row('upper','drop').at15,row('upper','unread').at15],[128069,0,195811])
for(const [wait,count,errors] of [[0,78966,1147],[2,105743,7959],[4,111905,10331],[8,115102,11689],[15,115782,11968]]){
 const retained=risk.filter(x=>x.wait===wait)
 assert.deepEqual(retained.map(x=>x.seed),seeds)
 assert.equal(sum(retained,'count'),count)
 assert.equal(sum(retained,'fallbackWrong'),errors)
 assert.equal(iid['at'+wait],count)
 for(const r of retained)assert.equal(r.count,all.find(x=>x.seed===r.seed&&x.style==='iid'&&x.trial==='drop')['at'+wait])
}
console.log('Verified 3,072 seed/condition rows, 36 aggregates and 1,280 coverage comparisons.')
