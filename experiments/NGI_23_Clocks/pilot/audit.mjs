// Independent checks of NGI 23 tables and unrestricted-loss support.
// Run after all three groups, passing the directory of binary inputs.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {experiment, observe, score, stream} from './gaps.mjs'

function csv(file){
  const [header,...lines]=readFileSync(file,'utf8').trim().split(/\r?\n/)
  const keys=header.split(',')
  return lines.map(line=>{
    const columns=line.split(',')
    assert.equal(columns.length,keys.length)
    return Object.fromEntries(keys.map((k,i)=>[k,columns[i]]))
  })
}
const folder=process.argv[2]
assert(folder)
// 047 reads z from the ninth double. A lower launch at tick zero would
// invalidate the no-upper-flip assumption through the first round trip.
for(const base of [15100,25100,35100,45100])for(let seed=base;seed<base+128;seed++){
  const file=readFileSync(folder+'/'+seed+'.bin')
  assert.equal(file.length,5000*9*8)
  assert(file.readDoubleLE(64)>=0)
}
const total=(rows,key)=>rows.reduce((n,r)=>n+Number(r[key]),0)
const key=r=>[r.kind,r.arm,r.rule,r.wait].join()
const pooled=(rows)=>{
  const groups=new Map()
  for(const r of rows){
    const k=key(r)
    if(!groups.has(k))groups.set(k,[])
    groups.get(k).push(r)
  }
  return groups
}

// Independent positive construction of possible routes. Enumerate hidden
// destination and upper launch including absence, then propagate each
// candidate transition forward to its own deadline. No backward search.
const states=[[-1,-1],[1,-1],[-1,1],[1,1]]
const silent=[null,0,1,2]
const cache=new Map()
function choices(t,a,b){
  const k=JSON.stringify([t<=30,t<46,a,b])
  if(cache.has(k))return cache.get(k)
  const next=states.map(([low,high])=>{
    const results=new Set()
    const lowers=a?[a.turn?-low:low]:t<46?[low]:[-1,1]
    for(const l of lowers){
      const targets=t<=30?[null]:a?[(a.j-l+3)%3]:l===low?silent:[0,1,2]
      for(const target of targets)for(const j of silent){
        const h=j!==null&&j===target?-high:high
        if(b&&(j===null||(j-h+3)%3!==b.d||(b.exit!==null&&b.exit!==j)))continue
        results.add(states.findIndex(([x,y])=>l===x&&h===y))
      }
    }
    return [...results]
  })
  cache.set(k,next)
  return next
}
let checks=0
function checkSupport(obs){
  const {out}=stream(obs,'any')
  const route=[]
  let live=[0,1,2,3]
  for(let t=16;t<obs.length;t+=2)route[t]=choices(t,obs[t-30],obs[t])
  for(let t=16;t<obs.length;t+=2){
    const forward=[]
    for(const i of live)for(const j of route[t][i])forward.push([i,j])
    assert(forward.length)
    live=[...new Set(forward.map(x=>x[1]))]
    if(!obs[t]&&(t<46||obs[t-30]))continue
    // Keep the originating edge distinct while trying all eligible continuations.
    let paths=forward.map(([i,j])=>[1<<(4*i+j),[j]])
    for(let dt=0;dt<=14;dt+=2){
      if(dt&&t+dt<obs.length){
        paths=paths.map(([bit,from])=>[bit,[...new Set(from.flatMap(i=>route[t+dt][i]))]])
      }
      const h=[0,2,14].indexOf(dt)
      if(h<0)continue
      const mask=paths.reduce((m,[bit,ends])=>ends.length?m|bit:m,0)
      assert.equal(mask,out[h][t])
      checks++
    }
  }
  return out
}
let rowsChecked=0
for(const [group,n,seeds,anchors,wrong] of [
  ['original',256,[15100,15101,25100,25101],33982,0],
  ['fresh',128,[35100,35101,35106],17649,0],
  ['split',128,[35100,35101,35111],6376,793]
]){
  const rows=csv(group+'.csv')
  const stats=pooled(rows)
  const totals=csv(group+'.summary.csv')
  const delays=pooled(csv(group+'.time.csv'))
  assert.equal(rows.length,n*132)
  assert.equal(stats.size,132)
  assert.equal(totals.length,132)
  for(const r of totals){
    const cohort=stats.get(key(r))
    assert.equal(new Set(cohort.map(x=>x.seed)).size,n)
    for(const name of Object.keys(r).slice(4,-2))assert.equal(+r[name],total(cohort,name))
    const times=(delays.get(key(r))??[]).map(x=>+x.elapsed).sort((a,b)=>a-b)
    assert.equal(times.length,+r.restored)
    const h=times.length/2
    assert.equal(r.median,times.length?String((times[Math.ceil(h)-1]+times[Math.floor(h)])/2):'')
    assert.equal(r.meanWidth,r.rule==='trust'&&+r.conflicts?'':(r.width/r.heard).toFixed(4))
  }
  for(const r of rows){
    assert.equal(+r.heard,+r.correct+(+r.wrong)+(+r.declines))
    if(r.rule!=='trust'||r.kind==='clean')assert.equal(+r.wrong+(+r.badAlarm)+(+r.badCall)+(+r.conflicts),0)
  }
  rowsChecked+=rows.length
  for(const e of csv(group+'.gap.csv'))assert.equal(+e.actualTurns%2,+e.odd)
  for(const e of csv(group+'.turn.csv'))assert.equal(+e.fourteen,2)
  const inv=csv(group+'.inverse.csv')
  assert.equal(total(inv,'wrong'),wrong)
  const clean=csv(group+'.anchors.csv').filter(x=>x.kind==='clean'&&x.arm==='raw')
  assert.equal(total(clean,'ties'),anchors)
  for(const seed of seeds){
    const exp=experiment(folder,seed,group==='split'?seed+10000:0)
    for(const kind of ['clean','one','10','turn'])for(const arm of ['raw','accepted']){
      const {obs}=observe(exp,seed,kind,arm)
      const masks=checkSupport(obs)
      for(const [i,wait] of [0,2,14].entries()){
        const label=[kind,arm,'any',wait].join()
        const row=stats.get(label).find(r=>+r.seed===seed)
        for(const [k,v] of Object.entries(score(exp,obs,masks[i])))assert.equal(v,+row[k])
      }
    }
  }
}
console.log({rowsChecked,checks})
