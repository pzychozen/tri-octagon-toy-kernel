// Prospective acknowledgment addressing. Inputs at the decision point are
// lower pin detections and tick only. No decision sees the packet it can buy.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {experiment,observe,stream,mod,single,split,rows,sg,N} from '../pilot/gaps.mjs'
const dir=process.argv[2], W=[0,2,14], n=N-14
const sign=m=>single(split(m,rows(12)))
const runs=[],stats=new Map(),phase=new Map(),training=[]
function features(pins){
  const {out:[now,later],fail}=stream(pins,'any',[0,14])
  assert.equal(fail,-1)
  const xs=[]
  for(let t=16;t<n;t+=2)if(pins[t]){
    const a=pins[t], ambiguous=sign(now[t])<0
    const key=[t%12,a.d,+a.turn,+!!pins[t-2],pins[t-30]?.j??3,+ambiguous].join('/')
    xs.push({t,key,ambiguous})
  }
  return {xs,later}
}
const stripped=obs=>obs.map(a=>a&&{d:a.d,j:a.j,turn:a.turn,exit:null})
// Learn an observable proxy for the individual benefit of one read:
// the cone alone gives a unique exit where pins by +14 would not.
// No ground truth, ledger, verdict or hidden pole used in fitting.
for(let i=0;i<128;i++){
  const seed=15100+i,{obs}=observe(experiment(dir,seed),seed,'10')
  const {xs,later}=features(stripped(obs))
  for(const {t,key} of xs){
    const value=+(sign(later[t])<0&&obs[t].exit!==null)
    const z=stats.get(key)??{seen:0,hits:0}
    stats.set(key,{seen:z.seen+1,hits:z.hits+value})
    const a=phase.get(t%12)??{seen:0,hits:0}
    phase.set(t%12,{seen:a.seen+1,hits:a.hits+value})
    training.push(value)
  }
}
const avg=a=>a.reduce((s,x)=>s+x,0)/a.length
const mean=avg(training)
function estimate(key,table=stats){
  const {hits,seen}=table.get(key)??{hits:0,seen:0}
  return (hits+8*mean)/(seen+8)
}
// Threshold for skipping to the final slot is the mean score. With two
// slots remaining use the mean of max(score, mean) on training contacts.
const cutoffs=table=>[0,mean,[...table.keys()].reduce((s,k)=>s+table.get(k).seen*Math.max(mean,estimate(k,table)),0)/training.length]
const threshold=cutoffs(stats),clock=cutoffs(phase)
const policies=['none','every','fixed1','fixed2','fixed3','uncertain','phase','fitted']
function choose(xs,policy){
  const reads=new Set()
  let spent=false
  for(const [i,{t,key,ambiguous}] of xs.entries()){
    const slot=i%3
    if(!slot)spent=false
    if(spent&&policy!=='every')continue
    const inspect=policy==='every'||policy==='fixed'+(slot+1)||
      (policy==='uncertain'&&(ambiguous||slot===2))||
      (policy==='phase'&&(slot===2||estimate(t%12,phase)>=clock[2-slot]))||
      (policy==='fitted'&&(slot===2||estimate(key)>=threshold[2-slot]))
    if(inspect){reads.add(t);spent=true}
  }
  if(!['none','every'].includes(policy)){
    assert(reads.size>=Math.floor(xs.length/3)&&reads.size<=Math.ceil(xs.length/3))
  }
  return reads
}
function grade(exp,tape,xs,group,seed,loss){
  const pins=stripped(tape),all=policies.map(policy=>{
    const reads=choose(xs,policy)
    // No packet admitted on the 14-tick tail. All arms can hear its pins.
    const input=pins.map((a,t)=>reads.has(t)?tape[t]:a)
    const {out,fail}=stream(input,'any',W)
    assert.equal(fail,-1)
    return {policy,reads,out}
  })
  for(const {policy,reads,out} of all)for(const [index,wait] of W.entries()){
    let ok=0,wrong=0,skip=0
    for(const {t} of xs){
      const p=sign(out[index][t])
      if(p<0)skip++
      else if(mod(pins[t].d+sg(p))===exp.frames[t].due.j)ok++
      else wrong++
    }
    assert.equal(ok+wrong+skip,xs.length)
    assert.equal(wrong,0)
    runs.push({group,seed,loss,policy,wait,contacts:xs.length,reads:reads.size,ok,wrong,skip,
      value100:100*(ok-wrong)-10*reads.size-wait*xs.length})
  }
}
for(const group of ['fresh','split'])for(let seed=35100;seed<35228;seed++){
  const exp=experiment(dir,seed,group==='split'?seed+10000:0)
  for(const loss of ['clean','10']){
    const {obs}=observe(exp,seed,loss),pins=stripped(obs),{xs}=features(pins)
    if(seed===35100){
      // Every partial tape must produce the same decisions through its end.
      for(const end of [100,500,2500]){
        const cut=features(pins.slice(0,end)).xs
        assert.deepEqual(cut,xs.filter(a=>a.t<end))
        for(const policy of policies)assert.deepEqual([...choose(cut,policy)],
          [...choose(xs,policy)].filter(t=>t<end))
      }
    }
    grade(exp,obs,xs,group,seed,loss)
  }
}
report('fit',[...stats,...phase].map(([key,{seen,hits}])=>({key,seen,hits})))
const sums=new Map()
for(const r of runs){
  const {group,loss,policy,wait}=r,k=[group,loss,policy,wait].join('/')
  const z=sums.get(k)??{group,loss,policy,wait,contacts:0,reads:0,ok:0,wrong:0,skip:0,value100:0}
  for(const name of Object.keys(z).slice(4))z[name]+=r[name]
  sums.set(k,z)
}
function report(name,data){
  const file=new URL(name+'.csv',import.meta.url)
  const text=[Object.keys(data[0]),...data.map(Object.values)].map(x=>x.join(',')).join('\n')+'\n'
  if(process.argv.includes('--write'))writeFileSync(file,text)
  else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),text)
}
report('runs',runs)
report('summary',[...sums.values()])
console.log('Training contacts and thresholds',training.length,threshold,clock)
console.log('Verified',runs.length,'rows and',sums.size,'aggregate conditions')
