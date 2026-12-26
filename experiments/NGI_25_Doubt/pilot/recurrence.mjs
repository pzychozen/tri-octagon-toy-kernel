// Exploratory check. The signature was chosen after inspecting the examples.
// This never feeds the decision policy. Counts concern reused histories.
import assert from 'node:assert/strict'
import {pair,scene,episode,knock,full} from './decide.mjs'
const folder=process.argv[2]
assert(folder)
const counts=new Map()
function record(key,a,b){
  if(!counts.has(key))counts.set(key,{n:0,used:0,better:0,worse:0,change:0,net100:0})
  const row=counts.get(key)
  row.n++
  const issued=!a.acts.every((v,i)=>v===b.acts[i])
  row.used+=+issued
  assert.equal(b.log.knocks-a.log.knocks,+issued)
  row.better+=+(b.log.effects>a.log.effects)
  row.worse+=+(b.log.effects<a.log.effects)
  row.change+=b.log.effects-a.log.effects
  row.net100+=b.log.net100-a.log.net100
}

for(let seed=135100;seed<135228;seed++){
  const T=pair(seed,folder)
  for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
    const env=scene(T,seed,D,b,calendar),donor=episode(env,2,full)
    for(const mode of [0,1]){
      const observe=extra=>episode(env,mode,{...knock(48),stop:'interval',mask:56,extra},donor)
      const stop=observe(0)
      if(stop.log.witness<0)continue
      const retry=observe(1)
      record('excluded',stop,retry)
      // Only arrivals that narrow the mask qualify. Other contacts can
      // intervene. The comparison is complete at the contradiction.
      let remaining=[18,19,20]
      const records=[]
      for(let t=b;t<=stop.log.witness;t+=2)if(stop.heard[t]>=0){
        assert.equal(stop.heard[t],retry.heard[t])
        const fits=[18,19,20].filter(d=>t>=2*d&&env.L.pin[t-2*d]>=0)
        const next=remaining.filter(d=>fits.includes(d))
        if(next.length<remaining.length)records.push({fits:fits.join('/'),pin:stop.heard[t]})
        remaining=next
      }
      assert.equal(remaining.length,0)
      if(records.map(r=>r.fits).join(',')!=='18/20,19')continue
      record('pattern',stop,retry)
      if(records[0].pin===records[1].pin){
        record('samePin',stop,retry)
        if(seed!==135157)record('samePinWithout135157',stop,retry)
      }else record('differentPin',stop,retry)
    }
  }
}
assert.equal(counts.get('excluded').net100,804)
console.table(Object.fromEntries(counts))
