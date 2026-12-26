// NGI 19. Read-only NGI 18 trajectories. No native or portal dynamics change.
// Run node check.mjs SAMPLE_DIRECTORY [--write] from a copy beside NGI 18.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,tape,run} from '../../NGI_18_Encounter/observer.mjs'

const dir=process.argv[2], D=15, bout=24
assert(dir,'Supply directory containing 8110.bin through 8237.bin')
const slots=[0,2,4,6,8,10], rows=new Map(), witness=[]
function calendar(seed){
  const A=read(dir,seed), B=read(dir,seed^1)
  const T=tape(A,A,seed,{origin:30,delay:D,reader:'relative',mixed:false})
  // Same eligible contacts under empty, own and neighbouring-seed payloads.
  // Rule 3 chooses direction by side alone, even at an empty encounter.
  assert.equal(T.p.period,12)
  const log=[]
  run(T,3,log)
  const hits=log.filter(r=>r[3]!==-1)
  if(seed===8166)assert.deepEqual([hits.length,hits.reduce((n,r)=>n+r[3],0)],[2386,117])
  if(hits.length<64)return
  return hits.slice(0,64).map(([t,side,j,own])=>{
    assert.equal(side,t%2) // tape tests actual 047 gatePair, Z and angular reach
    const a=A.omega[t],b=B.omega[t-D]
    let re=0,im=0
    for(let k=0;k<6;k+=2){
      re+=a[k]*b[k]+a[k+1]*b[k+1]
      im+=a[k]*b[k+1]-a[k+1]*b[k]
    }
    return {t,own,foreign:+(re*re+im*im>=.99)}
  })
}

// A controller sees only the clock and, after spending a poll/listening tick,
// a current eligible packet's verdict. No packet sets neither flag nor timer.
// Apply the same paid schedule to both alarm systems. The direct reader gets
// the trigger packet. The sentinel can forward only a one-bit wake command.
function listen(end,side,slot,periodicOnly,inspect){
  let until=-1, polls=0,awakeTicks=0
  for(let t=0;t<=end;t++){
    if(t<=until){awakeTicks++; inspect(t,true); continue}
    const phase=slot===6?Math.floor(t/12)%6:slot
    if(t%12!==slots[phase]+side)continue
    polls++
    if(inspect(t,false)&&!periodicOnly)until=t+bout
  }
  return {polls,awakeTicks}
}
function grade(key,metrics){
  if(!rows.has(key))rows.set(key,{})
  const r=rows.get(key)
  for(const [k,v] of Object.entries(metrics))r[k]=(r[k]||0)+v
}
function trial(C,index,seed,start,world,side,slot){
  const genuine=i=>start>=0&&i>=start&&i<start+4
  const verdict=i=>genuine(i)?C[i].own:world==='foreign'?C[i].foreign:0
  const useful=start>=0?C.slice(start,start+4).filter(x=>x.own).length:0
  const phase=slot===6?'cycle':'fixed',group=(side?'upper,':'lower,')+(start<0?'only':'burst')+','+world+','+phase+','
  for(const periodicOnly of [true,false]){
    const observations=[]
    const {polls,awakeTicks}=listen(C.at(-1).t,side,slot,periodicOnly,(t,awake)=>{
      const i=index.get(t)
      if(i===undefined)return false
      const bit=verdict(i)
      observations.push({i,t,awake,bit})
      return bit
    })
    const probes=observations.filter(o=>!o.awake)
    const alarms=periodicOnly?[]:probes.filter(o=>o.bit)
    const trueAlarm=alarms.find(o=>genuine(o.i))
    const falseWakes=alarms.filter(o=>!genuine(o.i)).length
    const sleptThrough=!observations.some(o=>genuine(o.i))
    for(const mode of periodicOnly?['periodic']:['sentinel','direct+bout']){
      const split=mode==='sentinel'
      const outcomes=observations.filter(o=>o.bit&&(!split||o.awake))
      const passes=outcomes.filter(o=>genuine(o.i))
      const first=passes[0],detected=+(!!first)
      const falseOuter=outcomes.length-passes.length
      // One unit per content check plus one per cross-clock command.
      // Polling and awake-tick counts are separate for other resource prices.
      const inner=split?probes.length:0,outer=observations.length-inner
      const commands=split?alarms.length:0
      grade(group+mode,{
        episodes:1,useful:+!!useful,passing:useful,polls,awakeTicks,inner,outer,commands,
        cost:inner+outer+commands,wakes:alarms.length,falseWakes,falseWakeRuns:+!!falseWakes,
        trueWakeRuns:+!!trueAlarm,wakeDelay:trueAlarm?trueAlarm.t+1-C[start].t:0,
        outerFalse:falseOuter,outerFalseRuns:+!!falseOuter,
        detected,missed:+!!useful-detected,blindUseful:+(!!useful&&sleptThrough),
        outerHits:passes.length,missedPassing:useful-passes.length,
        delay:first?first.t-C[start].t:0
      })
      if(seed===8166&&start===11&&world==='empty'&&split){
        witness.push([side?'upper':'lower',phase,slot,probes.filter(o=>genuine(o.i)).map(o=>o.t).join('|'),
          alarms.map(o=>o.t+1).join('|'),passes.map(o=>o.t).join('|')])
      }
    }
  }
}
let qualified=0
for(let seed=8110;seed<=8237;seed++){
  const C=calendar(seed)
  if(!C)continue
  qualified++
  if(seed===8166)assert.deepEqual(C.slice(11,15).map(c=>[c.t,c.own]),[162,174,186,198].map(t=>[t,1]))
  const index=new Map(C.map((c,i)=>[c.t,i]))
  for(const world of ['empty','foreign'])for(const side of [0,1])for(let slot=0;slot<=6;slot++){
    trial(C,index,seed,-1,world,side,slot)
    for(let start=8;start<=55;start++)trial(C,index,seed,start,world,side,slot)
  }
}
assert.equal(qualified,98)
const out=[]
for(const [key,v] of rows){
  const [side,scenario,world,phase,mode]=key.split(',')
  if(scenario==='burst'){
    const n=phase==='fixed'?6:1
    assert.deepEqual([v.episodes,v.useful,v.passing],[4704*n,2685*n,10149*n])
  }
  if(world==='empty')assert.equal(v.falseWakes+v.outerFalse,0)
  if(mode==='sentinel'){
    const d=rows.get([side,scenario,world,phase,'direct+bout'].join(','))
    assert.equal(d.outer,v.outer+v.inner)
    assert.equal(d.cost+v.commands,v.cost)
    assert(d.detected>=v.detected)
  }
  if(!out.length)out.push(['side','scenario','background','phase','reader',...Object.keys(v)])
  out.push([key,...Object.values(v)])
}
function csv(file,table){
  const data=table.map(r=>r.join(',')).join('\n')+'\n'
  const url=new URL(file,import.meta.url)
  if(process.argv.includes('--write'))writeFileSync(url,data)
  else assert.equal(readFileSync(url,'utf8').replaceAll('\r',''),data)
}
csv('results.csv',out)
csv('seed8166.csv',[['side','plan','slot','burstChecks','wakeAt','outerMatches'],...witness])
console.log('Verified 98 eligible calendars.',witness)
