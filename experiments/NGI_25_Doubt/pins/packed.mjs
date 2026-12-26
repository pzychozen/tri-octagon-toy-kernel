import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {inspect,assign,save} from './store.mjs'
import {N,pair,scene,episode,full,knock} from '../pilot/decide.mjs'
const fixtures=JSON.parse(readFileSync(new URL('../../NGI_15_20261226/guard/bank.json',import.meta.url)))
// Age 1 is bit zero. Read age 40 before replacing the departing element.
// Two 32-bit JS lanes model 40 live bits. With fixed parity even ages alone
// need 20 bits, including the current oldest opportunity, prior to each shift.
function observe(pin,b,heard,faces){
 let lo=0,hi=0,half=0,digital=7,alerts=0,changes=0,reads=0,physical=0,witness=-1
 const initial=assign(faces,7)
 for(let t=0;t<N;t++){
  const slot=(t&1)===b,eligible=+(slot&&pin[t]>=0)
  if(heard[t]>=0){
   assert(eligible)
   reads++
   const raw=((hi>>3)&1)|((hi>>4)&2)|((hi>>5)&4)
   const compact=(half>>17)&7
   assert.equal(raw,compact)
   let ref=0
   for(let i=0;i<3;i++)if(t>=36+2*i&&pin[t-36-2*i]>=0)ref|=1<<i
   assert.equal(raw,ref)
   digital&=ref
   const before=inspect(faces),after=before&raw
   if(before!==after){
    changes++
    physical+=assign(faces,after)
   }
   assert.equal(inspect(faces),digital)
   if(!after&&witness===-1){witness=t;alerts++}
  }
  if(slot)half=((half<<1)|eligible)&0xfffff
  hi=((hi<<1)|(lo>>>31))&255;lo=(lo<<1)|eligible
  // Relative counter differences are invariant under simultaneous increments.
  // These replay checks simulate only the counter portion of a portal update.
  for(const f of faces)f.counter=(f.counter+1)%12
 }
 assert.equal(inspect(faces),digital)
 return {reads,changes,physical,initial,alerts,witness,digital}
}
const data=[]
for(const base of [115100,135100])for(let seed=base;seed<base+128;seed++){
 const T=pair(seed,process.argv[3])
 for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
  const env=scene(T,seed,D,b,calendar)
  for(const reply of [0,1]){
   const e={...env,replyOnly:!!reply},donor=episode(e,2,full)
   for(const mode of [0,1]){
    const r=episode(e,mode,{...knock(48),stop:'interval',mask:56},donor)
    const keep=episode(e,mode,knock(48),donor)
    const f=fixtures[data.length%fixtures.length].f.map(o=>({counter:o.counter}))
    const v=observe(e.L.pin,b,r.heard,f)
    assert.equal(v.witness,r.log.witness)
    assert(!reply||v.digital&(1<<(D-18)))
    if(seed===115100&&calendar==='free'&&D===20&&b===1&&!mode&&!reply)assert.equal(v.witness,757)
    data.push({base,seed,D,b,calendar,reply,mode,...v,keep100:keep.log.net100,mask100:r.log.net100})
   }
  }
 }
}
const summary=[]
for(const base of [115100,135100])for(const reply of [0,1]){
 const rs=data.filter(r=>r.base===base&&r.reply===reply)
 const row={base,reply,n:rs.length}
 for(const field of ['reads','changes','physical','initial','alerts','keep100','mask100'])row[field]=rs.reduce((s,x)=>s+x[field],0)
 for(let i=0;i<8;i++)row['mask'+i]=rs.filter(x=>x.digital===i).length
 summary.push(row)
}
assert.equal(summary[0].alerts,810)
assert.equal(summary[0].mask100+summary[1].mask100,12308992)
assert.equal(summary[0].keep100+summary[1].keep100,12281518)
save('packed',summary);save('episodes',data);console.table(summary)
