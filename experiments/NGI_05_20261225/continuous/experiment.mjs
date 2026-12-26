// Offline 05 evaluator. No trajectory is restored or substituted after learning.
// Usage from this directory: node experiment.mjs [root-of-toy-repo] [output-directory]
import assert from 'node:assert/strict'
import {writeFileSync,mkdirSync} from 'node:fs'
import {resolve} from 'node:path'
import {methods,make,advance,observe,present,slotRead,slotWrite,degree,input,
  scale,rotate,aspect,startRows,rngFor} from './receiver.mjs'
const dist=resolve(process.argv[3]??'results')
mkdirSync(dist,{recursive:true})
const N=64, size=N*16
const seed=6432914, rng=rngFor(seed), placebo=rngFor(seed+1), rows=startRows(seed+2,N)
const gauss=()=>Math.sqrt(-2*Math.log(1-rng()))*Math.cos(2*Math.PI*rng())
const rndsign=()=>rng()<.5?1:-1
const samples=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const noiseLevels=[0,1,3,5,10]
function reassigned(){
  const bits=samples(16,j=>j<8)
  for(let i=15;i>0;i--){const k=Math.floor((i+1)*placebo());[bits[i],bits[k]]=[bits[k],bits[i]]}
  return bits
}
// Factorial signs within each matched geometry and preparation. For every
// history before lesson k, the sign requested there is exactly balanced.
// Thus the reassigned tape is a pre-shuffled copy of the eight/eight flag
// multiset at each position. The counts are checked after the runs.
const bank=rows.map(row=>{
  const turn=(2*rng()-1)*Math.PI, bearing=(2*rng()-1)*Math.PI
  const axes=[...input,...input.map(z=>rotate(z,turn))]
  const x=Number(rng()<.5),y=2+Number(rng()<.5)
  const lessons=[x,1-x,y,5-y].map(k=>({k,t:rndsign()*(.25+.4*rng()),shuffle:reassigned()}))
  const queries=axes.flatMap((_,k)=>[1,-1].map(b=>({k,t:b*(.75+.50*rng()),error:gauss()})))
  return {row,turn,bearing,axes,lessons,queries}
})
// Independent realizability test. All four target-aligned axes must fit
// in a single open semicircle. This score is never sent to an episode.
function ceiling(axes,targets){
  const angles=axes.map(([x,y],i)=>Math.atan2(targets[i]*y,targets[i]*x)).sort((x,y)=>x-y)
  const gaps=angles.map((x,j)=>(angles[j+1]??angles[0]+2*Math.PI)-x)
  return (Math.max(...gaps)-Math.PI)/2/degree
}
const clean=[0,1,2,3].flatMap(k=>[1,-1].map(b=>({k,t:b})))
function read(s,axes,targets,probes,noise=0){
  const ok=[true,true,true,true], gains=[], misses=[0,0]
  let blank=0
  for(const {k,t,error} of probes){
    const z=scale(rotate(axes[k],noise===0?0:noise*degree*error),t)
    const o=s.slots?slotRead(s,k,t):observe(s,z)
    const hit=o.response===targets[k]*Math.sign(t)
    const group=k>>1
    ok[k]&&=hit

    misses[group]+=+!hit
    blank+=+(o.response===0)
    if(t>0)gains[k]=o.gain
  }
  return {old:+(ok[0]&&ok[1]),fresh:+(ok[2]&&ok[3]),both:+ok.every(Boolean),
    oldX:+ok[0],oldY:+ok[1],missOld:misses[0],missNew:misses[1],blank,gains}
}
const traces={}, trials=[], summary=[], stress=[]
const diff=(a,b)=>Math.max(Math.abs(a[0]-b[0]),Math.abs(a[1]-b[1]))
const total=(rows,f)=>rows.reduce((a,r)=>a+Number(f(r)),0)
const maximum=(rows,f)=>Math.max(...rows.map(f))
const min=(rows,f)=>Math.min(...rows.map(f))
const avg=(rows,f)=>total(rows,f)/rows.length
const yes=(rows,key)=>total(rows,x=>x[key])
const fname=n=>resolve(dist,n)
function write(name,rows){
  const cols=Object.keys(rows[0])
  const data=[cols.join(','),...rows.map(row=>cols.map(k=>row[k]).join(','))]
  writeFileSync(fname(name+'.csv'),data.join('\n')+'\n')
}
function after(s,trial,tgt,noise){
  const {axes,queries}=trial
  const snapshot=JSON.stringify(s)
  const reading=read(s,axes,tgt,queries,noise)
  // Includes both full face states, counters, map and extra memory.
  assert.equal(JSON.stringify(s),snapshot)
  return reading
}

for(const method of methods){
  const runs=[], sweep=noiseLevels.map(()=>[])
  for(const [group,trial] of bank.entries()){
    const {row,axes,lessons,bearing,turn}=trial
    let flags=[0,0,0,0], possible=0
    for(let code=0;code<16;code++){
      const target=samples(4,j=>(code>>j)&1?-1:1)
      const aperture=ceiling(axes,target), feasible=+(aperture>0), safe=+(aperture>=5)
      possible+=feasible
      const s=make(method,row,bearing)
      let initial,afterOne,phaseMiss=0,oldGain,rejected=0,shifts=0
      let firstOld=true,keptAll=true,peakAspect=s.slots?null:aspect(s.T)
      let beforeHold=null,oldTrace=null,maxMotion=0
      const verbose=method==='arc'||method==='arc_guard'
      // The evaluator alone can watch the earlier positive-sign cues at
      // every tick. Nothing measured here goes to the receiver.
      let weakest=1, checks=0
      const monitor=verbose?()=>{
        for(const k of [0,1]){
          const o=observe(s,axes[k])
          if(o.response!==target[k])throw Error('a previously learned sign was lost')
          weakest=Math.min(weakest,Math.abs(o.gain))
          checks++
        }
      }:undefined
      const trace=[]
      for(const [i,{k,t,shuffle}] of lessons.entries()){
        const z=scale(axes[k],t)
        const o=s.slots?slotRead(s,k,t):observe(s,z)
        // The evaluator alone knows the labels and target associations.
        const wrong=o.response!==target[k]*Math.sign(t)
        flags[i]+=+wrong
        phaseMiss+=+wrong
        const prev=s.width
        const lessonFlag=method==='arc_reassigned'?shuffle[code]:method==='arc_always'?true:wrong
        const edit=s.slots?slotWrite(s,k,wrong):
          present(s,z,o,lessonFlag,method==='squeeze_reassigned'?shuffle[code]:undefined)
        rejected+=+edit.reject
        shifts+=+(Math.abs(edit.turn)>1e-12)
        advance(s,1,i>=1?monitor:undefined)
        if(!s.slots)peakAspect=Math.max(peakAspect,aspect(s.T))
        const out=read(s,axes,target,clean)
        if(verbose)trace.push({lesson:i+1,line:k,amplitude:t,input:z,powers:o.powers,
          real:o.r,imag:o.i,reply:o.response,wrong,flag:edit.flag,deltaDeg:edit.d/degree,
          prevHalfDeg:prev===null?null:prev/degree,appliedDeg:edit.turn/degree,
          rejected:edit.reject,halfDeg:s.width/degree,gainAfterTick:out.gains})
        if(i===1){
          advance(s,4096,monitor)
          initial=after(s,trial,target,0)
          oldGain=initial.gains
          oldTrace=initial.gains.slice(0,2)
        }
        if(i>=2){
          if(i===2)afterOne=out.old
          maxMotion=Math.max(maxMotion,diff(oldGain,out.gains))
          firstOld&&=!!out.oldX
          keptAll&&=!!out.old
          beforeHold=out
        }
      }
      advance(s,4096,monitor)
      const scores=noiseLevels.map(sigma=>after(s,trial,target,sigma))
      scores.forEach((score,j)=>sweep[j].push(score))
      const post=scores[0]
      assert.deepEqual([post.oldX,post.oldY,post.fresh],[beforeHold.oldX,beforeHold.oldY,beforeHold.fresh])
      const gainChange=diff(oldGain,post.gains)
      const move=diff(beforeHold.gains,post.gains)
      const rowResult={method,group,code,rotation_deg:turn/degree,feasible,safe,best_half_deg:aperture,
        teaching_errors:phaseMiss,rotations:shifts,rejected,old_at_start:initial.old,
        old_observations:checks,weakest_observed:verbose?weakest:null,
        new_before:initial.fresh,new_misses_before:initial.missNew,
        old_after_one:afterOne,old_kept_all:+(initial.old&&keptAll&&post.old),
        X_kept_all:+(initial.oldX&&firstOld&&post.oldX),old_final:post.old,new_final:post.fresh,
        complete:post.both,never_lost_and_complete:+(initial.old&&keptAll&&post.both),
        old_misses:post.missOld,new_misses:post.missNew,
        gain_change:gainChange,max_gain_change:Math.max(maxMotion,gainChange),
        old_hold_drift:move,aspect_peak:peakAspect,aspect_final:s.slots?null:aspect(s.T),
        min_old_abs:Math.min(...post.gains.slice(0,2).map(Math.abs)),
        min_all_abs:Math.min(...post.gains.map(Math.abs)),
        half_deg:s.width==null?null:s.width/degree}
      for(let j=0;j<scores.length;j++){
        rowResult['both_'+noiseLevels[j]+'deg']=scores[j].both
        rowResult['old_misses_'+noiseLevels[j]+'deg']=scores[j].missOld
        rowResult['new_misses_'+noiseLevels[j]+'deg']=scores[j].missNew
      }
      runs.push(rowResult)
      if(!s.slots)assert(post.both<=feasible)
      if(method==='arc'||method==='arc_guard'){
        const guarded=method==='arc_guard'
        assert.equal(rowResult.old_kept_all,1)
        assert.equal(checks,2*(8192+3))
        if(guarded)assert(weakest>Math.sin(5*degree))
        assert.equal(post.both,guarded?safe:feasible)
        assert(rowResult.min_old_abs>=Math.sin(s.width)-1e-10)
        if(post.both)assert(Math.abs(s.width/degree-aperture)<1e-8)
        const save=key=>traces[key]??={group,code,method,target,rotation_deg:turn/degree,
          hidden_offset_deg:bearing/degree,axes,realizable_margin_deg:aperture,trace,
          old_after_first_hold:oldTrace,all_after_last_hold:post.gains,
          held_out:trial.queries}
        if(!guarded&&post.both&&gainChange>.01)save('first_success_with_gain_change')
        if(!guarded&&post.both&&!initial.fresh)save('first_learned_new_pair')
        if(!guarded&&!post.both)save('first_incompatible')
        if(guarded&&feasible&&!safe)save('first_price_of_margin')
        if(!guarded&&post.both&&!scores[1].both)save('first_one_degree_loss')
      }
    }
    assert.equal(possible,8)
    // The true stream is balanced. In a placebo arm the independent
    // reassignment can break that balance after the first intervention.
    if(!method.endsWith('reassigned'))assert.deepEqual(flags,[8,8,8,8])
  }
  trials.push(...runs)
  const active=runs.filter(x=>x.old_at_start)
  summary.push({method,episodes:runs.length,teaching_errors:yes(runs,'teaching_errors'),prior_pairs:active.length,
    X_retained:yes(runs,'X_kept_all'),retained_both_throughout:yes(runs,'old_kept_all'),
    new_before:yes(runs,'new_before'),new_misses_before:yes(runs,'new_misses_before'),
    new_gained:total(runs,x=>!x.new_before&&x.new_final),new_lost:total(runs,x=>x.new_before&&!x.new_final),
    old_both_final:yes(runs,'old_final'),new_both_final:yes(runs,'new_final'),
    all_four:yes(runs,'complete'),all_without_prior_loss:yes(runs,'never_lost_and_complete'),
    all_on_feasible:yes(runs.filter(x=>x.feasible),'complete'),all_on_infeasible:yes(runs.filter(x=>!x.feasible),'complete'),
    rejected:yes(runs,'rejected'),aspect_max:method.startsWith('slots')?null:maximum(runs,x=>x.aspect_peak),
    mean_old_gain_change:method.startsWith('slots')?null:avg(runs,x=>x.gain_change),
    peak_old_gain_change:method.startsWith('slots')?null:maximum(runs,x=>x.max_gain_change),
    min_old_abs:min(runs,x=>x.min_old_abs),max_old_hold_drift:maximum(runs,x=>x.old_hold_drift)})
  sweep.forEach((scores,j)=>{
    stress.push({method,jitter_sd_deg:noiseLevels[j],reads_per_pair:4*size,old_errors:yes(scores,'missOld'),
      new_errors:yes(scores,'missNew'),abstain:yes(scores,'blank'),episodes:size,
      old_both:yes(scores,'old'),new_both:yes(scores,'fresh'),all_four:yes(scores,'both'),
      kept_clean_all:scores.filter((x,i)=>x.both&&runs[i].complete).length})
  })
  console.log(method,summary.at(-1).retained_both_throughout,summary.at(-1).new_both_final,summary.at(-1).all_four)
}
const nFeasible=total(trials.slice(0,size),x=>x.feasible)
assert.equal(nFeasible,size/2)
assert.equal(summary.at(-1).all_four,size)
assert(traces.first_learned_new_pair&&traces.first_success_with_gain_change&&traces.first_incompatible&&traces.first_price_of_margin)
write('episodes',trials)
write('summary',summary)
write('noise',stress)
writeFileSync(fname('traces.json'),JSON.stringify(traces,null,2)+'\n')
writeFileSync(fname('design.json'),JSON.stringify({N,seed,degree,noiseLevels,input,bank},null,1)+'\n')
