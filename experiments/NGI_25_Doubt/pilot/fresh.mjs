// Frozen replication of the three-delay retry comparison and the groups
// from recurrence.mjs. No adaptive forecasting or policy training needed.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {pair,scene,episode,knock,cheap,full} from './decide.mjs'

const folder=process.argv[2]
assert(folder,'Supply the binary sample directory')
const cases=[]
const policy={...knock(48),stop:'interval',mask:56}
function group(e,a,b){
  let remaining=[18,19,20]
  const history=[]
  for(let t=e.b;t<=a.log.witness;t+=2){
    assert.equal(a.acts[t],b.acts[t])
    assert.equal(a.heard[t],b.heard[t])
    if(a.heard[t]<0)continue
    const fits=[18,19,20].filter(d=>t>=2*d&&e.L.pin[t-2*d]>=0)
    const next=remaining.filter(d=>fits.includes(d))
    if(next.length<remaining.length)history.push({fits:fits.join('/'),pin:a.heard[t]})
    remaining=next
  }
  if(a.log.witness<0)return 'open'
  assert.equal(remaining.length,0)
  if(history.map(r=>r.fits).join(',')!=='18/20,19')return 'other'
  return history[0].pin===history[1].pin?'samePin':'differentPin'
}
for(let seed=175100;seed<175228;seed++){
  const T=pair(seed,folder)
  for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
    const scene0=scene(T,seed,D,b,calendar)
    for(const replyOnly of [false,true]){
      const e={...scene0,replyOnly},donor=episode(e,2,full)
      for(const mode of [0,1]){
        const play=p=>episode(e,mode,p,donor)
        const stop=play(policy),once=play({...policy,extra:1})
        const recent=play(cheap(24)),keep=play(knock(48))
        const label=group(e,stop,once)
        const when=stop.acts.findIndex((v,i)=>v!==once.acts[i])
        const used=+(when>=0)
        const a=stop.log,c=once.log
        assert.equal(c.witness,a.witness)
        assert.equal(c.knocks-a.knocks,used)
        if(used){
          assert(when>a.witness&&a.witness>=0)
          assert.equal(stop.acts[when],0)
          assert.equal(once.acts[when],1)
        }else assert.deepEqual(a,c)
        if(replyOnly)assert.equal(a.witness,-1)
        if(a.witness===-1)assert.deepEqual(stop.acts,keep.acts)
        const effectDelta=c.effects-a.effects,launchDelta=c.launch-a.launch
        const delta100=c.net100-a.net100
        assert.equal(delta100,100*effectDelta-launchDelta-2*used)
        if(seed===175210&&D===19&&b===1&&calendar==='free'&&mode===0&&!replyOnly){
          assert.equal(label,'samePin')
          assert.deepEqual([a.witness,when,a.effects,c.effects],[409,507,107,22])
          assert.deepEqual([stop.heard[287],stop.heard[409],e.Uexit[526]],[0,0,1])
          assert.deepEqual([stop.qpost[526],once.qpost[526],stop.heard[545],once.heard[545]],[-1,1,-1,0])
        }
        cases.push({seed,D,b,calendar,mode,reply:+replyOnly,group:label,witness:a.witness,when,used,
          stopEffects:a.effects,onceEffects:c.effects,effectDelta,launchDelta,
          stop100:a.net100,once100:c.net100,delta100,
          recent100:recent.log.net100,keep100:keep.log.net100})
      }
    }
  }
}
assert.equal(cases.length,6144)
const file=new URL('fresh.csv',import.meta.url)
const text=[Object.keys(cases[0]),...cases.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file,text)
else assert(readFileSync(file,'utf8').replaceAll('\r','')===text,'fresh.csv changed')

// Aggregate matched histories per native seed pair before leave-one-out.
// A zero is retained for pairs without a qualifying history.
function summary(rows){
  const byPair=Array(128).fill(0)
  for(const r of rows)byPair[r.seed-175100]+=r.delta100
  const plus=byPair.filter(x=>x>0).length,minus=byPair.filter(x=>x<0).length
  const sum=k=>rows.reduce((s,r)=>s+r[k],0)
  const net=sum('delta100'),best=Math.max(...byPair),worst=Math.min(...byPair)
  return {n:rows.length,used:sum('used'),better:rows.filter(r=>r.effectDelta>0).length,
    worse:rows.filter(r=>r.effectDelta<0).length,change:sum('effectDelta'),gain:net/100,
    plus,minus,best:best?byPair.indexOf(best)+175100:'',bestPts:best/100,withoutBest:(net-best)/100,
    worst:worst?byPair.indexOf(worst)+175100:'',worstPts:worst/100,withoutWorst:(net-worst)/100}
}
const ordinary=cases.filter(r=>!r.reply)
const pattern=r=>r.group==='samePin'||r.group==='differentPin'
const entries={
  all:cases,replyOnly:cases.filter(r=>r.reply),ordinary,
  paired:ordinary.filter(r=>r.calendar==='paired'),free:ordinary.filter(r=>r.calendar==='free'),
  excluded:ordinary.filter(r=>r.witness>=0),pattern:ordinary.filter(pattern),
  other:ordinary.filter(r=>r.group==='other'),
  samePin:ordinary.filter(r=>r.group==='samePin'),differentPin:ordinary.filter(r=>r.group==='differentPin')
}
for(const c of ['paired','free'])for(const k of ['samePin','differentPin']){
  entries[c+'_'+k]=entries[k].filter(r=>r.calendar===c)
}
console.table(Object.fromEntries(Object.entries(entries).map(([label,rows])=>[label,summary(rows)])))
console.table(['all','replyOnly','ordinary','paired','free'].map(label=>{
  const pick=entries[label],score=k=>pick.reduce((s,r)=>s+r[k+'100'],0)/100
  return {label,recent:score('recent'),keep:score('keep'),stop:score('stop'),once:score('once')}
}))
