// Execute in Node with the running lab port. Optional second argument writes the reproducible study CSV.
import {strict as assert} from 'node:assert'
import {writeFileSync,readFileSync} from 'node:fs'
import {input,build,measure,reflect,defaults,study,release} from '../web/probe-math.js'
const url='http://127.0.0.1:'+Number(process.argv[2]||49739)+'/api/'
const {token}=await (await fetch(url+'init')).json()
const get=async source=>{
  const res=await fetch(url+'probe',{method:'POST',headers:{'Content-Type':'application/json','X-Lab':token},body:JSON.stringify({source})})
  assert(res.ok)
  return input(await res.arrayBuffer(),source==='january')
}
const raw=await get('january')
const {s,worlds:[f,g]}=build(raw,{},true)
assert.deepEqual([s.n,s.resets,s.on,s.end,g.exit,f.exit],[60000,770,400,770,773,0])
assert.deepEqual([s.norm[771]<1e-10,s.norm[772]>1e-10,s.eligible[772]===0],[true,true,true])
assert.equal(s.cause.filter(a=>a&1).length,4)
assert.equal(s.cause.filter(a=>a&2).length,769)
assert.equal(f.events.correct,770)
assert.equal(f.events.shape,770)
assert.equal(f.events.six,1155)
assert.deepEqual(g.lag.slice(0,5).map(v=>v.n),[371,1,1,0,0])
assert.deepEqual(g.lag[0],{n:371,correct:329,shape:73,ambiguous:0,hits:659,six:387,twelve:799,space:389,first:400})
for(const k of ['free','gravity']){
  const lines=readFileSync(new URL('../../037_Event_Gated_Export/triangle_'+k+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
  for(const row of lines.slice(1)){
    const [step,q,cls,,mag,,,err]=row.split(',')
    const w=k==='free'?f:g
    assert.equal(w.cls[step],+cls);assert.equal(s.q[step]%4,+q)
    assert(Math.abs(w.mag[step]-mag)<1e-12&&Math.abs(w.err[step]-err)<1e-10)
  }
}
const w=new Float64Array(18)
for(const sign of [1,-1])for(let i=0;i<700;i++){
  let x=sign*i/13,r=1
  w[0]=x;w[3]=r
  while(Math.abs(x)>1){x=2*Math.sign(x)-x;r*=-1}
  reflect(w,0,'fold');assert(Math.abs(x-w[0])<1e-12);assert.equal(w[3],r)
}
assert.equal(measure(new Float64Array(18),0,1).cls,-1)
const initial=g.path.slice(770*18,771*18)
const same={initial,q:2,dt:.05,G:1}
const fixed=study(same)
const prep=study({...same,prepare:{start:g.path.slice(399*18,400*18),sectors:s.q.slice(400,771)}})
assert.equal(fixed.once.exit,3)
for(let i=1;i<=2;i++)for(let k=0;k<18;k++)
  assert(Math.abs(fixed.once.path[i*18+k]-g.path[(770+i)*18+k])<1e-8)
for(const r of fixed.trials){
  assert.equal(r.loss,2);assert.equal(r.exit,-1)
  assert(r.trace.extent.every(x=>x<=1))
}
assert.equal(fixed.control.loss,33)
assert.equal(fixed.trials.at(-1).back,15)
assert(prep.trials.some(t=>!t.trace.match[0]))
assert(prep.trials.some(t=>t.trace.match[0]))
const ref=.09152387589455
const refined=[2048,4096,8192,16384].map(sub=>release(initial,2,.05,1,3,sub))
for(const r of refined)assert(Math.abs(r.firstFine*r.dt-ref)<=r.dt/r.sub)
const rows=[['state','substeps','G','wall','horizon','class_at_release','first_fine_loss_time','first_fine_match_after_miss_time','first_missed_tick','first_matching_tick_after_miss','box_exit_tick']]
for(const [state,series] of [['fixed',fixed.trials],['fixed_short',refined],['controls',[fixed.once,fixed.control]],['from_399',prep.trials]]){
  for(const r of series){
    const time=t=>t<0?'':t*r.dt
    rows.push([state,r.sub,r.G,r.wall,r.steps,r.trace.cls[0],time(r.firstFine),time(r.fineReturn),r.loss<0?'':r.loss,r.back<0?'':r.back,r.exit<0?'':r.exit])
  }
}
const scenarios=rows.map(r=>r.join(',')).join('\n')+'\n'
console.log(scenarios)
if(process.argv[3])writeFileSync(process.argv[3],scenarios)
const fresh=build(raw,{...defaults,n:1201,sub:1},false)
assert.equal(fresh.worlds[1].exit,0)
assert.equal(fresh.worlds[1].lag[3].n,1)
const run=await get('20261224-075609-de3726')
const first=build(run,{...defaults,n:5000,after:1},false)
assert.equal(first.s.n,5000)
assert.equal(first.worlds[1].exit,0)
const silent=build(run,{...defaults,n:25,after:60000,turn:180},false)
assert.equal(silent.s.on,0)
assert.equal(silent.worlds[1].lag[0].n,0)
console.log('Three-body and retention checks passed.')
