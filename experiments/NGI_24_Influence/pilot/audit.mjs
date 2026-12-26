// Finite-memory check of the handoff's 88-bit pin reader, with an external
// tick and known fixed lag. No native, gate, controller or flight state is
// stored in the reader. Two-bit letters use 0 for blank and 1..3 for A..C.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {pair,det} from './listen.mjs'

export function packed(){
  return new Uint8Array(11)
}
const lagCap=20, expiry=40

// Read the oldest mark before replacing it. Only the first ten bytes
// represent destinations. Byte 11 has two sign/valid bits and six age bits.
// A missing target means no launch. Damage to the launch log is excluded.
export function tick(bytes,t,D,target,arrival){
  assert(D>=1&&D<=lagCap)
  const slot=t%(2*D), index=slot>>2, shift=2*(slot%4)
  const old=(bytes[index]>>shift)&3
  const k=old===0?null:old-1
  bytes[index]=(bytes[index]&~(3<<shift))|((target===null?0:target+1)<<shift)
  const age=(bytes[10]>>2)+1
  const last=age<=expiry?bytes[10]&3:0
  let preSign=null, confirmedRemoteTick=null
  if(k===null||k===arrival){
    bytes[10]=last?(age<<2)|last:0
  }else if(arrival===null){
    bytes[10]=0
  }else{
    preSign=(arrival-k+3)%3===1?1:-1
    const fresh=preSign>0?2:1
    if(last&&last!==fresh)confirmedRemoteTick=t-age-D
    bytes[10]=fresh
  }
  return {oldTarget:k,preSign,confirmedRemoteTick}
}

function rows(name){
  const data=readFileSync(new URL(name+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
  const columns=data.shift().split(',')
  return data.map(line=>{
    const fields=line.split(',')
    return Object.fromEntries(columns.map((c,i)=>[c,fields[i]]))
  })
}
const idx=(s,D,start,i)=>[s,D,start,i].join()
const selected=r=>r.world==='prior'?r.policy==='search'&&r.start==='1':r.policy==='proof'&&+r.D>15

// Independent replay. Actions use only local opportunities and whether any
// arrival occurred. Under the priced table, the proof flag can be erased.
// The event bus, controller, witness and truth log are outside the 88 bits.
function replay(T,r,comparison,witness){
  const D=+r.D, start=+r.start, seed=+r.seed
  const offsets=[0,start], poles=[1,1], readers=[packed(),packed()]
  const flights=Array.from({length:D},()=>[null,null])
  const truth=[new Uint8Array(5000),new Uint8Array(5000)]
  const ledger=[[],[]], last=[null,null]
  const stats=[0,1].map(()=>({known:0,latency:0,maxWait:0,far:0,heard:0,effects:0}))
  const advantage=[0,0],heard=[false,false]
  let moves=0
  for(let t=0;t<5000;t++){
    const moved=i=>{offsets[i]=1-offsets[i];moves++}
    if(r.policy==='search'){
      if(t&&t%12===0&&!stats[0].heard)moved(0)
    }else if(t%120===0){
      const side=(t/120)%2
      if(!heard[side]&&advantage[side]<0)moved(side)
      heard.fill(false)
      advantage.fill(0)
    }
    const due=flights[t%D], now=[null,null], frame={t}
    for(let i=0;i<2;i++){
      const local=stats[i], before=poles[i]
      const j=T[i].pin[t], pin=j<0?null:j
      const open=(t+offsets[i])%2===i
      if(pin!==null)advantage[i]+=open?1:-1
      const active=open&&pin!==null
      const source=due[1-i]
      const arrival=active&&source!==null&&(T[i].reach[t]&(1<<source))?source:null
      const flip=arrival!==null&&arrival===pin
      if(flip)poles[i]*=-1
      const target=active?(pin+3-poles[i])%3:null
      now[i]=target
      const answer=tick(readers[i],t,D,target,arrival)
      // Verify each decision using an independent full-history reference.
      // Do not feed the ledger or the pre-sign back to the packed reader.
      const old=ledger[i][t-2*D]??null
      ledger[i].push(target)
      assert.equal(old,answer.oldTarget)
      let expected=null
      if(old!==null&&arrival===null)last[i]=null
      if(old!==null&&arrival!==null&&old!==arrival){
        const sign=det(old,arrival)
        if(last[i]&&last[i].sign!==sign)expected=last[i].t-D
        last[i]={sign,t}
      }
      assert.equal(expected,answer.confirmedRemoteTick)
      if(seed===35103&&t>=333&&t<=365){
        if(i)frame.truth={pin,target,arrival,flip,before,after:poles[i]}
        else frame.local={pin,target,arrival,...answer}
      }
      // Grade only after the answer. Neither remote signs nor remote
      // destination records are available to tick().
      truth[i][t]=+flip
      if(arrival!==null){
        heard[i]=true
        local.heard++
        local.effects+=truth[1-i][t-D]
      }
      if(answer.confirmedRemoteTick!==null){
        const u=answer.confirmedRemoteTick
        assert.equal(truth[1-i][u],1)
        const delay=t-D-u
        local.known++
        local.latency+=delay
        local.maxWait=Math.max(local.maxWait,delay)
        if(delay>2)local.far++
      }
    }
    if(frame.local)witness.frames.push(frame)
    flights[t%D]=now
  }
  for(const side of [0,1]){
    const ref=comparison.get(idx(seed,D,start,side))
    for(const k of ['known','latency','far','maxWait'])assert.equal(stats[side][k],+ref[k])
  }
  assert.deepEqual([stats[0].heard,stats[1].heard,moves,stats[0].effects,stats[0].effects+stats[1].effects],
                   [+r.lower,+r.upper,+r.moves,+r.lowFlips,+r.effects])
  return stats
}

if(import.meta.main){
  const folder=process.argv[2]
  assert(folder)
  const weights=rows('weights').filter(w=>w.name==='proof')
  assert.equal(weights.length,18)
  for(const w of weights)assert.equal(+w.action,+((+w.context)===6))
  const expected=rows('test').filter(selected)
  const comparison=new Map(rows('additional').filter(selected).map(r=>[idx(r.seed,r.D,r.start,r.side),r]))
  assert.equal(expected.length,1408)
  assert.equal(comparison.size,2816)
  const witness={seed:35103,upperSeed:45103,delay:15,start:1,policy:'search',frames:[]}
  let last=-1,T,held=0,priorLower=0,max=0
  for(const r of expected){
    if(last!==+r.seed){
      last=+r.seed
      T=pair(last,folder)
    }
    const [lower,upper]=replay(T,r,comparison,witness)
    max=Math.max(max,lower.maxWait,upper.maxWait)
    if(r.world==='prior')priorLower+=lower.known
    else held+=lower.known+upper.known
  }
  assert.deepEqual([priorLower,held,max],[11269,306956,40])
  assert.equal(witness.frames.length,33)
  const W=t=>witness.frames[t-333]
  assert.deepEqual([333,334,335].map(t=>W(t).local.target),[1,null,2])
  assert.deepEqual([363,365].map(t=>W(t).local.arrival),[0,0])
  assert.deepEqual([363,365].map(t=>W(t).local.preSign),[-1,1])
  assert.equal(W(365).local.confirmedRemoteTick,348)
  assert.equal(W(348).truth.flip,true)
  const saved=new URL('witness.json',import.meta.url)
  if(process.argv.includes('--write'))writeFileSync(saved,JSON.stringify(witness,null,2)+'\n')
  else assert.deepEqual(JSON.parse(readFileSync(saved,'utf8')),witness)
  console.log({histories:expected.length,priorLower,held,max})
}
