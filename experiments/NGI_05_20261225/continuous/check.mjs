// Independent geometry-only audit, without Lab imports. Reads the generated
// evidence, enumerates all separating cells, and reverses the lesson blocks.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
const directory=resolve(process.argv[2]??'results')
const read=f=>readFileSync(resolve(directory,f),'utf8')
const csv=f=>{
  const [head,...rows]=read(f).trim().split(/\r?\n/).map(line=>line.split(','))
  return rows.map(row=>Object.fromEntries(head.map((k,i)=>[k,k==='method'?row[i]:Number(row[i])])))
}
const runs=csv('episodes.csv'), metrics=csv('summary.csv'), noise=csv('noise.csv')
const {N,bank}=JSON.parse(read('design.json'))
const rad=Math.PI/180, circle=2*Math.PI
const mod=r=>(r%circle+circle)%circle
const angle=([x,y])=>Math.atan2(y,x)
const near=(x,y)=>assert(Math.abs(x-y)<1e-9,'difference: '+(x-y))
const sum=(a,key)=>a.reduce((s,t)=>s+t[key],0)
const cells=axes=>{
  const boundaries=axes.flatMap(u=>[mod(angle(u)-Math.PI/2),mod(angle(u)+Math.PI/2)]).sort((a,b)=>a-b)
  return boundaries.map((left,j)=>{
    const right=boundaries[j+1]??boundaries[0]+circle
    assert(right>left)
    const c=(right+left)/2
    const margins=axes.map(v=>Math.cos(angle(v)-c))
    return {sign:margins.map(Math.sign),c,w:(right-left)/2,margins}
  })
}
// Independent greedy acceptance with complete sets of feasible cells.
// This is a diagnostic, never consulted during training.
function audit(axes,target,order,threshold){
  const kept=[]
  let last,jumps=0
  for(const i of order){
    const test=[...kept,i]
    const found=cells(test.map(j=>axes[j])).filter(x=>x.sign.every((s,t)=>s===target[test[t]]))
    assert(found.length<=1)
    if(found.length&&found[0].w>=threshold*rad){
      kept.push(i);last=found[0]
    }else jumps++
  }
  const projection=axes.map(v=>Math.cos(angle(v)-last.c))
  const miss=projection.map((g,i)=>Math.sign(g)!==target[i])
  return {old:+(!miss[0]&&!miss[1]),fresh:+(!miss[2]&&!miss[3]),miss,
    center:last.c,half:last.w/rad,jumps,projection}
}
const outcomes=['arc','arc_guard'].map(method=>({
  method,forwardOld:0,forwardNew:0,reverseOld:0,reverseNew:0,
  retainedReads:0,weakest:1
}))
assert.equal(N,bank.length)
assert.equal(metrics.length,12)
for(const m of metrics){
  const block=runs.filter(x=>x.method===m.method)
  assert.equal(block.length,N*16)
  assert.equal(sum(block,'complete'),m.all_four)
  assert.equal(sum(block,'old_final'),m.old_both_final)
  assert.equal(sum(block,'new_final'),m.new_both_final)
  assert.equal(sum(block,'new_before'),m.new_before)
  if(!m.method.endsWith('reassigned')){
    assert.equal(m.new_before,N*4)
    assert.equal(m.new_misses_before,N*16*2)
  }
  for(const row of noise.filter(y=>y.method===m.method)){
    const suffix=row.jitter_sd_deg+'deg'
    assert.equal(sum(block,'old_misses_'+suffix),row.old_errors)
    assert.equal(sum(block,'new_misses_'+suffix),row.new_errors)
    assert.equal(sum(block,'both_'+suffix),row.all_four)
  }
}
for(const [group,{axes,lessons,queries}] of bank.entries()){
  near(Math.cos(angle(axes[0])-angle(axes[1])),-0.5)
  near(Math.cos(angle(axes[2])-angle(axes[3])),-0.5)
  for(const {t,shuffle} of lessons){
    assert(Math.abs(t)>=.25&&Math.abs(t)<.65)
    assert.equal(shuffle.filter(Boolean).length,8)
  }
  for(const {t} of queries)assert(Math.abs(t)>=.75&&Math.abs(t)<1.25)
  const order=lessons.map(x=>x.k)
  assert.deepEqual(order.slice(0,2).sort(),[0,1])
  assert.deepEqual(order.slice(2,4).sort(),[2,3])
  const reverse=[...order.slice(2),...order.slice(0,2)]
  const possible=cells(axes)
  assert.equal(new Set(possible.map(v=>v.sign.join(','))).size,8)
  for(const stats of outcomes){
    const batch=runs.filter(row=>row.group===group&&row.method===stats.method)
    assert.deepEqual(batch.map(t=>t.code),Array.from({length:16},(_,i)=>i))
    const counts=Array.from({length:4},()=>Array(4).fill(0))
    for(const episode of batch){
      const old=episode.code%4,fresh=Math.floor(episode.code/4)
      counts[old][fresh]++
      const target=axes.map((_,i)=>((episode.code>>i)&1)?-1:1)
      const ok=possible.find(v=>v.sign.every((d,j)=>d===target[j]))
      assert.equal(+!!ok,episode.feasible)
      if(ok)near(ok.w/rad,episode.best_half_deg)
      const guard=stats.method==='arc_guard'?5:0
      const a=audit(axes,target,order,guard),b=audit(axes,target,reverse,guard)
      assert.equal(a.old,episode.old_final)
      assert.equal(a.fresh,episode.new_final)
      assert.equal(a.jumps,episode.rejected)
      near(a.half,episode.half_deg)
      assert.equal(a.old*b.fresh,1)
      assert.equal(a.fresh,b.old)
      for(const sd of [0,1,3,5,10]){
        const errors=[0,0]
        // Independent direct projections against the center of the last
        // retained cell. Positive and negative cues share the target rule.
        const c=a.center
        for(const q of queries){
          const y=Math.sign(Math.cos(c-angle(axes[q.k])-sd*q.error*rad))
          errors[q.k>>1]+=+(y!==target[q.k])
        }
        assert.equal(errors[0],episode['old_misses_'+sd+'deg'])
        assert.equal(errors[1],episode['new_misses_'+sd+'deg'])
      }
      stats.forwardOld+=a.old;stats.forwardNew+=a.fresh
      stats.reverseOld+=b.old;stats.reverseNew+=b.fresh
      stats.retainedReads+=episode.old_observations
      stats.weakest=Math.min(stats.weakest,episode.weakest_observed)
    }
    assert(counts.flat().every(x=>x===1))
  }
}
console.log(JSON.stringify(outcomes,null,2))
console.log('All counts, all 4 × 4 assignments and all five angle perturbation checks passed.')
