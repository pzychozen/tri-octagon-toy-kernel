// Recompute the sensitivity within seed pairs and isolate each decisive launch.
// This is a grader. The controller never reads the paired tape or truth.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {pair,mod,N,scene,episode,full,knock} from './decide.mjs'

const folder=process.argv[2]
assert(folder)
const path=f=>new URL(f,import.meta.url)
const read=f=>readFileSync(path(f),'utf8')
function *rows(name){
  const [header,...lines]=read(name+'.csv').trim().split(/\r?\n/)
  const keys=header.split(',')
  for(const line of lines){
    const parts=line.split(',')
    assert.equal(parts.length,keys.length)
    const r=Object.fromEntries(keys.map((k,i)=>[k,parts[i]]))
    if('launch' in r&&'net100' in r){
      assert.equal(+r.net100,100*r.effects-r.launch-2*(+r.probes+(+r.knocks)))
      assert(+r.effects<=+r.returns)
    }
    yield r
  }
}
const totals={}
for(const file of ['episodes','alarm','restart','stops','retry']){
  let n=0
  for(const r of rows(file))n++
  totals[file]=n
}
assert.deepEqual(totals,{episodes:33792,alarm:3072,restart:36864,stops:101376,retry:43008})
const retries=[...rows('retry')]
function sensitivity(rule){
  const results=new Map()
  for(const r of retries)if(r.name===rule||r.name===rule+'Once'){
    const k=[r.seed,r.D,r.b,r.calendar,r.mode,r.reply].join()
    if(!results.has(k))results.set(k,{})
    results.get(k)[r.name]=r
  }
  assert.equal(results.size,6144)
  let improved=0,declined=0,tied=0,changes=0,delta=0
  const net=new Map()
  for(const r of results.values()){
    const a=r[rule],b=r[rule+'Once']
    const effect=b.effects-a.effects,cost=b.net100-a.net100
    if(effect>0)improved++
    else if(effect<0)declined++
    else tied++
    if(+a.reply)assert.equal(cost,0)
    changes+=effect
    delta+=cost
    net.set(+a.seed,(net.get(+a.seed)??0)+cost)
  }
  assert.equal(net.size,128)
  const pairsImproved=[...net.values()].filter(n=>n>0).length
  const contribution=net.get(135157)
  return {rule,improved,declined,tied,pairsImproved,effects:changes,score:delta/100,contribution:contribution/100,without:(delta-contribution)/100}
}
const sensitivityRows=['exact','interval'].map(sensitivity)
assert.deepEqual(sensitivityRows.map(x=>[x.score,x.without]),[[68.98,-6.72],[8.04,-67.78]])
assert.deepEqual([sensitivityRows[0].pairsImproved,sensitivityRows[0].improved,sensitivityRows[0].declined],[14,17,13])

const pin=n=>n>=0?n:null
function demonstrate(seed,D,b=1,mode=0){
  const calendar='free'
  const e=scene(pair(seed,folder),seed,D,b,calendar)
  const donor=episode(e,2,full)
  const simulate=opts=>episode(e,mode,{...knock(48),stop:'interval',mask:56,...opts},donor)
  const stop=simulate({}),once=simulate({extra:1})
  const first=field=>stop[field].findIndex((v,i)=>v!==once[field][i])
  const witness=stop.log.witness,retry=first('acts'),upper=first('qpost'),returnTick=first('heard')
  assert(witness>=0&&retry>witness)
  assert.deepEqual([upper,returnTick],[retry+D,retry+2*D])
  assert.deepEqual(once.acts,simulate({force:retry}).acts)
  assert.equal(stop.acts[retry],0)
  assert.equal(once.acts[retry],1)
  assert.equal(e.flags[upper]^mode,1)
  // Only store the observations that actually eliminate delays. Letter
  // identity is for the viewer and does not enter the eligibility test.
  const observations=[],delays=[18,19,20]
  let p=1,remaining=delays
  for(let t=b;t<=retry;t+=2){
    if(stop.heard[t]===e.L.pin[t]&&stop.heard[t]>=0)p=-p
    if(stop.heard[t]<0||t>witness)continue
    const fits=delays.filter(d=>t>=2*d&&e.L.pin[t-2*d]>=0)
    const updated=remaining.filter(d=>fits.includes(d))
    if(updated.length<remaining.length){
      observations.push({t,pin:stop.heard[t],openings:fits.map(d=>t-2*d),fits,remaining:updated})
    }
    remaining=updated
  }
  const target=mod(e.L.pin[retry]-p)
  assert.equal(remaining.length,0)
  assert.equal(observations.at(-1).t,witness)
  assert.equal(target,e.Uexit[upper])
  const summary=x=>({launch:x.log.launch,knocks:x.log.knocks,effects:x.log.effects,
    score:x.log.net100/100,pole:x.qpost[upper],heard:pin(x.heard[returnTick])})
  const frames=[]
  for(let t=witness-2;t<=returnTick+2;t++){
    const lower=t%2===b,remote=(t-D)%2===b
    frames.push({t,pin:lower?pin(e.L.pin[t]):null,stopLaunch:stop.acts[t]&1,onceLaunch:once.acts[t]&1,
      stopHeard:pin(stop.heard[t]),onceHeard:pin(once.heard[t]),upperPin:remote?pin(e.Uexit[t]):null,
      stopPole:remote?stop.qpost[t]:null,oncePole:remote?once.qpost[t]:null})
  }
  return {seed,upperSeed:seed+10000,D,b,calendar,mode,witness,retry,upper,returnTick,observations,
    stop:summary(stop),once:summary(once),target,upperPin:e.Uexit[upper],frames}
}
const cases=[demonstrate(115100,20),demonstrate(135157,18),demonstrate(135157,20),demonstrate(175132,19,0,1)]
assert.deepEqual(cases.map(x=>[x.witness,x.retry,x.upper,x.returnTick,x.stop.effects,x.once.effects]),[
  [757,783,803,823,30,100],[829,859,877,895,33,104],[833,861,881,901,29,34],[220,366,385,404,62,13]
])
assert.deepEqual(cases[3].observations.map(x=>[x.t,x.pin,x.fits]),[[198,0,[18,20]],[220,0,[19]]])
for(const x of [cases[0],cases[3]]){
  assert.deepEqual([x.upperPin,x.stop.pole,x.once.pole,x.stop.heard,x.once.heard],[1,-1,1,2,0])
}
const trace={cases,sensitivity:sensitivityRows}
if(process.argv.includes('--write'))writeFileSync(path('witness.json'),JSON.stringify(trace,null,2)+'\n')
else assert.deepEqual(JSON.parse(read('witness.json')),trace)
console.log(totals)
console.table(sensitivityRows)
