// Four local offset decisions retained across an isolated break.
// The only feedback to an actor is its own contact count and the short-delay
// pin certificate. The hidden high gate, pole and reversal record grade a run.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {pair,inspect,state,mod} from '../pilot/listen.mjs'
const B=128, cycle=4*B, blocks=24, T=B*blocks, idle=4096, wash=48
const methods=['fixed','quiet','contact','proof','contactLock','proofLock','contactRetry','proofRetry']
function initial(){return {clock:0,bits:0,valid:0,miss:0}}
function action(m,policy){
  if(policy==='fixed')return 0
  const index=policy==='quiet'?0:m.clock>>7
  return m.bits>>index&1
}
function feedback(m,policy,heard,confirmed){
  const index=policy==='quiet'?0:m.clock>>7
  const reward=policy.startsWith('proof')?confirmed:heard
  const lock=policy.endsWith('Lock'),retry=policy.endsWith('Retry'),mask=1<<index
  if(reward){
    if(lock||retry)m.valid|=mask
    m.miss&=~mask
  }else if(retry&&(m.valid&mask)&&!(m.miss&mask)){
    m.miss|=mask // keep one silence as doubt, then reopen exploration
  }else if(policy!=='fixed'&&!(lock&&(m.valid&mask))){
    m.valid&=~mask;m.miss&=~mask;m.bits^=mask
  }
}
function disconnect(m){
  // Only the external controller remains powered. No queue, reference
  // oscillator, contact or elapsed-time reward survives into the new trial.
  const saved=m.bits+16*m.valid+256*m.miss
  for(let i=0;i<idle;i++)m.clock=(m.clock+1)%cycle
  assert.equal(m.clock,0);assert.equal(m.bits+16*m.valid+256*m.miss,saved)
  return {...m}
}
function stats(){
  return {heard:0,confirmed:0,effects:0,moves:0,matched:0,matchedSilent:0,locked:0,lockedWrong:0,allEffects:0}
}
function run(tapes,D,start,policy,m,freeze=false){
  const sent=[new Int8Array(T).fill(-1),new Int8Array(T).fill(-1)],pole=[1,1]
  const upperFlips=new Uint8Array(T), reader=state()
  const full=stats(),first=stats()
  let last=0
  for(let b=0;b<blocks;b++){
    const a=action(m,policy)
    const upper=start^((b>>1)&1)
    const score=stats()
    score.moves=+(last!==a)
    score.matched=+((a^upper)===(1^(D&1)))
    score.locked=m.valid>>(b%4)&1
    score.lockedWrong=score.locked*(1-score.matched)
    last=a
    for(let u=0;u<B;u++){
      const t=b*B+u
      for(const i of [0,1]){
        const j=tapes[i].pin[t],open=((t+(i?upper:a))&1)===i&&j>=0
        const incoming=sent[1-i][t-D]??-1
        const contact=open&&incoming>=0&&!!(tapes[i].reach[t]&(1<<incoming))
        const turn=contact&&incoming===j
        if(turn)pole[i]*=-1
        if(open)sent[i][t]=mod(j-pole[i])
        if(i){upperFlips[t]=+turn;continue}
        const k=sent[0][t-2*D]??-1
        const [at]=inspect(reader,t,k,contact?incoming:-1)
        if(u>=wash){
          score.heard+=+contact
          score.confirmed+=+(at>=b*B+wash)
        }
        // Grading only. No grade, schedule, phase-match label, upper sign or
        // actual reversal is passed into the actor or the certificate reader.
        if(at>=0)assert.equal(upperFlips[at-D],1)
        if(contact&&upperFlips[t-D]){
          score.allEffects++
          if(u>=wash)score.effects++
        }
      }
    }
    assert(score.confirmed<=score.effects&&score.effects<=score.heard)
    if(score.heard)assert.equal(score.matched,1)
    score.matchedSilent=+(score.matched&&!score.heard)
    if(!freeze)feedback(m,policy,score.heard,score.confirmed)
    m.clock=(m.clock+B)%cycle
    for(const k of Object.keys(full)){
      full[k]+=score[k]
      if(b<4)first[k]+=score[k]
    }
  }
  return {...full,net4:4*full.effects-full.moves,firstEffects:first.effects,
    firstMoves:first.moves,firstMatched:first.matched,firstNet4:4*first.effects-first.moves}
}
const records=[],training=[]
for(let i=0;i<128;i++){
  const train=pair(15100+i),datasets=[55100,35100].map(base=>[base,pair(base+i)])
  for(const D of [15,16])for(const start of [0,1])for(const method of methods){
    const learned=initial()
    const z=run(train,D,start,method,learned)
    const after=disconnect(learned)
    training.push({index:i,D,start,method,bits:after.bits,valid:after.valid,miss:after.miss,...z})
    assert.equal(z.lockedWrong,0)
    const variants=['fixed','quiet'].includes(method)?['reset']:['reset','keep','frozen','rotated']
    for(const [base,test] of datasets)for(const change of [0,1])for(const variant of variants){
      const m=variant==='reset'?initial():{...after}
      if(variant==='rotated')for(const k of ['bits','valid','miss'])m[k]=(m[k]>>1)|((m[k]&1)<<3)
      const initialBits=m.bits,initialValid=m.valid,initialMiss=m.miss
      const row=run(test,D,start^change,method,m,variant==='frozen')
      if((!change&&variant!=='rotated')||variant==='reset')assert.equal(row.lockedWrong,0)
      records.push({base,index:i,D,start,change,method,variant,initialBits,initialValid,initialMiss,finalBits:m.bits,finalValid:m.valid,finalMiss:m.miss,...row})
    }
  }
}
function summarize(records){
  const sums=new Map()
  for(const r of records){
    const {base,change,method,variant}=r
    const key=[base,change,method,variant].join('/')
    const s=sums.get(key)??{base,change,method,variant,n:0,productive:0}
    s.n++;s.productive+=+(r.effects>0)
    for(const k of Object.keys(stats()).concat('net4','firstEffects','firstMoves','firstMatched','firstNet4'))
      s[k]=(s[k]??0)+r[k]
    sums.set(key,s)
  }
  return [...sums.values()]
}
const summary=summarize(records)
// Pair on native seed, pooling the two delays and both upper starts within
// seed. Price sweeps rescore the same actions instead of retraining.
const paired=[]
for(const base of [55100,35100])for(const change of [0,1]){
  const table=new Map()
  for(const r of records)if(r.base===base&&r.change===change){
    const key=r.method+'_'+r.variant
    if(!table.has(key))table.set(key,Array.from({length:128},()=>({eff:0,moves:0})))
    const a=table.get(key)[r.index]
    a.eff+=r.effects;a.moves+=r.moves
  }
  for(const method of methods.slice(2)){
    const actor=method+'_keep',a=table.get(actor)
    for(const baseline of [method+'_reset','quiet_reset','contactLock_keep'])if(baseline!==actor){
      const b=table.get(baseline)
      for(const price of [0,.25,1,2]){
        const delta=a.map((x,i)=>x.eff-b[i].eff-price*(x.moves-b[i].moves))
        const gain=delta.reduce((x,y)=>x+y,0)
        paired.push({base,change,actor,baseline,price,gain,win:delta.filter(x=>x>0).length,
          tie:delta.filter(x=>x===0).length,loss:delta.filter(x=>x<0).length})
      }
    }
  }
}
save('paired',paired)
function save(name,rows){
  const file=new URL(name+'.csv',import.meta.url)
  const text=[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
  if(process.argv.includes('--write'))writeFileSync(file,text)
  else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),text)
}
save('training',training)
save('held',records)
save('summary',summary)
console.log(training.length,'training rows,',records.length,'test rows,',summary.length,'summary rows')
