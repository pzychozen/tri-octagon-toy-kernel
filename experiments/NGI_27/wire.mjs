// Two-slot upper -> lower spring link. An externally supplied gate command is
// intentionally the ONLY way a live-turn flag can affect this apparatus.
import assert from 'node:assert/strict'
import {existsSync,writeFileSync,readFileSync} from 'node:fs'
const here=new URL('./',import.meta.url)
const local=existsSync(new URL('../tri-octagon-toy-kernel/notebook/',here))
const web=new URL((local?'../tri-octagon-toy-kernel/':'../../')+'notebook/TriOcta_Lab/web/',here)
const {prepared}=await import(new URL('portal-gate-math.js',web))
const {link,springSignal}=await import('../NGI_07_20261225/gate/spring.mjs')
const {gatePair}=await import(new URL('return-gates.js',web))
const {portalPhysics:P}=await import(new URL('portal-math.js',web))
function store(name,rows){
  const file=new URL(name+'.csv',here),fields=Object.keys(rows[0])
  const data=[fields,...rows.map(x=>fields.map(k=>x[k]))].map(r=>r.join(',')).join('\n')+'\n'
  if(process.argv.includes('--write'))writeFileSync(file,data)
  else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),data)
}
let seed=47127
function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
const gaussian=()=>Math.sqrt(-2*Math.log(1-random()))*Math.cos(2*Math.PI*random())
const conditions={clean:0,noise:1e-4,loud:3e-4,blocked:0,offset:0,passive:0,forged:0}
const metric=[],bank=[]
for(let n=0;n<512;n++){
  const A=prepared('A',random()*6,Math.floor(random()*12),'Z')
  const B=prepared('B',random()*6,Math.floor(random()*12),'Z')
  // Warm the unlinked pair by a random number of additional independent ticks.
  for(let j=Math.floor(80*random());j>0;j--)link(A,B,false,'spring')
  for(const [kind,sigma] of Object.entries(conditions)){
    const errors=Array.from({length:3},()=>Array.from({length:3},()=>sigma*gaussian()))
    const response=(bit)=>{
      const a=P.copy(A), b=P.copy(B),obs=[]
      for(let j=0;j<3;j++){
        const tick=519+j
        const allowed=gatePair(30+30*tick+(kind==='offset'?15:0),.84,30,true,false).upper.open
        const code=kind==='passive'?0:kind==='forged'?1-bit:bit
        const v=b.v,h=b.h
        link(a,b,allowed&&kind!=='blocked'&&j===2*code,'spring')
        const [dh,dv,dn]=errors[j]
        obs.push(Math.abs(springSignal(h+dh,v+dv,b.v+dn,b.z)))
      }
      const present=obs.map(x=>x>.0003718742)
      const read=present[1]||present[0]===present[2]?-1:+present[2]
      return {read,obs}
    }
    const left=response(0),right=response(1)
    if(kind==='passive')assert.deepEqual(left,right)
    if(kind==='clean')assert.deepEqual([left.read,right.read],[0,1])
    if(kind==='blocked'||kind==='offset')assert.deepEqual([left.read,right.read],[-1,-1])
    if(kind==='forged')assert.deepEqual([left.read,right.read],[1,0])
    bank.push({kind,pair:n,zero:left.read,one:right.read})
  }
}
for(const kind of Object.keys(conditions)){
 const rows=bank.filter(x=>x.kind===kind)
 for(const bit of [0,1]){
   const picks=rows.map(r=>bit?r.one:r.zero)
   metric.push({kind,bit,correct:picks.filter(x=>x===bit).length,
     wrong:picks.filter(x=>x===1-bit).length,unread:picks.filter(x=>x===-1).length})
 }
}
store('responses',bank);store('wire',metric)
console.table(metric)
if(process.argv.includes('--seeds')){
  // Optional cross-repository rebuild. No birth metadata is a teaching label.
  const ex=new URL(process.env.NS_EXAMPLES?process.env.NS_EXAMPLES:
     (local?'../navier-stokes-three-pins/examples/':'../../../navier-stokes-three-pins/examples/'),here)
  for(const file of ['seed-data.js','seed-more.js','torus-model.js'])await import(new URL(file,ex))
  const T=globalThis.TorusModel, windows=[],counts=[]
  for(const [run,rows] of Object.entries({24:globalThis.SEED_DATA,...globalThis.SEED_MORE})){
    for(const mode of ['channel','combined','chiral','macro']){
      const totals=Array(424).fill(0)
      const sim=T.build(rows,{lo:1,hi:rows.length,count:rows.length,mode,gated:true,native:true,cycles:3,step:2})
      for(const r of sim.routes)for(let j=0;j<3;j++){
        const arrival=r.departure(j)+r.flight
        assert.equal(T.at(r,arrival).lap,j+1)
        const t=arrival+rows[0][0]+1 // one more tick, at the center
        assert.ok(t<totals.length*12)
        totals[Math.floor(t/12)]++
      }
      const n=totals.reduce((a,b)=>a+b,0)
      assert.equal(n,3*sim.routes.length)
      totals.forEach((arrivals,period)=>windows.push({run,mode,period,arrivals}))
      counts.push({run,mode,births:rows.length,routed:sim.routes.length,transits:n,
        windows:totals.filter(x=>x>0).length,busiest:Math.max(...totals)})
    }
  }
  store('return_slots',windows);store('seed_counts',counts)
  console.table(counts.filter(x=>x.mode==='channel'||x.run==='24'))
}
