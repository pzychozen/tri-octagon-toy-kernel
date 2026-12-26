// NGI 18. Only the two pole signs cross the intervention boundary.
// This replays recorded samples and never runs or changes the native recurrence.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const lab=new URL('../../../notebook/TriOcta_Lab/',import.meta.url)
const {simulate,defaults:p,readZ,az,dist,label}=await import(new URL('web/return-flow.js',lab))
const {gatePair}=await import(new URL('web/return-gates.js',lab))
const {signature,compareReturns,shiftChannels}=await import(new URL('web/return-identity.js',lab))

const file=name=>new URL(name,import.meta.url)
const load=id=>JSON.parse(readFileSync(new URL('runs/'+id+'/result.json',lab))).series
const s=load('20261224-221506-46baac')
assert.deepEqual(s,load('20261224-075609-de3726'))
const sim=simulate(s),f=sim.frames[19],own=signature(s,4),now=signature(s,19)
const pose=t=>gatePair((t%p.period)*360/p.period+p.origin,p.scale,p.offset,p.reverse,p.shared)
const point=(j,side)=>({angle:az(j),side,j,valid:true})
const pole=frame=>({upper:frame.upper,lower:frame.lower})
const start={upper:1,lower:1}

// Independent rendering of the exchange rule. Polarities, contact, content
// and readout are separate. Input/outgoing transport is supplied by the tape.
function transition(state,z,g,due,present,policy='local',spin=p.spin){
 const reach=(side,j)=>z.valid&&z.side===side&&!!(g.mask&(side===1?2:1))&&dist(z.angle,az(j))<=p.width+1e-9
 const launch=reach(z.side,z.j)
 const allowed=!!due&&reach(-due.side,due.dest)
 const same=allowed&&launch&&z.j===due.dest
 const a={...state}
 if(same&&policy!=='off'){
  if(z.side===1||policy==='both')a.upper*=-1
  if(z.side===-1||policy==='both')a.lower*=-1
 }
 const end=(z.j+spin*(z.side===1?a.upper:a.lower)+3)%3
 const route=launch?label(-z.side,end):null
 const test=allowed?compareReturns(present,due.payload,p.reader):null
 const status=!due?'none':!allowed?'blocked':!test.valid?'unknown':test.accepted?'received':'rejected'
 return {state:a,route,same,status,score:test?.score??null}
}
function validate(series,opts={}){
 const run=simulate(series,opts)
 let state=start
 for(const t of run.frames){
  const got=transition(state,readZ(series,t.t,p),pose(t.t),t.due,signature(series,t.t),opts.flip)
  assert.deepEqual(got.state,pole(t))
  assert.equal(got.route,t.out?label(-t.out.side,t.out.dest):null)
  assert.equal(got.status,t.verdict||'none')
  assert.equal(got.score,t.score)
  assert.equal(got.same,t.meeting)
  state=got.state
 }
 return run
}
validate(s)
for(const flip of ['off','both'])validate(s,{flip})
for(const payload of ['shift','silent']){
 const run=validate(s,{payload})
 assert.deepEqual(run.flips,sim.flips)
 assert.deepEqual(run.paths.map(t=>t.dest),sim.paths.map(t=>t.dest))
}
assert.deepEqual([f.t,f.due.t,label(f.due.side,f.due.j),label(f.out.side,f.out.j),f.verdict],[19,4,'UA','LC','rejected'])
assert.deepEqual(sim.flips.slice(0,3),[19,31,43])
assert.deepEqual(pole(sim.frames[18]),start)

// Force a quiet interval. Disable launches and discard all flights, including
// the one created at the intervention. This loop has no access to any tape.
const quiet={valid:false,j:-1,side:0,angle:null}
function hold({upper,lower}){
 let a={upper,lower}
 for(let i=0;i<4096;i++)a=transition(a,quiet,{mask:0},null,null).state
 assert.deepEqual(a,{upper,lower})
 return a
}
const probe=(a,poseAt,spin=p.spin)=>transition(a,point(2,-1),poseAt,null,null,'local',spin).route
const rows=[]
function grade(name,cut,signal,stored){
 const after=hold(stored),end=cut+4096,g=pose(end)
 const natural=transition(after,readZ(s,end,p),g,null,null)
 assert.equal(natural.route,null)
 const route=probe(after,g)
 assert.equal(route,after.lower===-1?'UA':'UB')
 assert.equal(probe(after,g,0),'UC')
 rows.push({condition:name,cut,verdict:signal.status,score:signal.score,immediate:signal.route,
  upper:after.upper,lower:after.lower,idleThrough:end,natural:natural.route,probe:route})
 return after
}
const packet=payload=>({...f.due,payload})
const interventions=[
 ['dropped',null],['actual',packet(own)],['cyclic',packet(shiftChannels(own))],
 ['empty',packet(null)],['compatible',packet(signature(s,13))],
 ['wrongGap',{...f.due,dest:0}],['flipOff',packet(own),'off'],
 ['flipBoth',packet(own),'both']
]
const outcomes={}
for(const [name,due,policy] of interventions){
 const got=transition(start,f.Z,f.g,due,now,policy)
 outcomes[name]=grade(name,19,got,got.state)
 // Cross-check the actual 047 observer with interventions confined to one
 // launch slot. There is no earlier arrival at tick 4. For the drop control,
 // censor that launch so there is no slot-4 packet to deliver on tick 19.
 if(name==='wrongGap')continue
 const series={...s}
 function set(key,v){series[key]=s[key].slice();series[key][4]=v}
 if(!due)set('Z_vec2',0)
 if(name==='cyclic'||name==='compatible'||name==='empty'){
  for(const prefix of ['mag','arg'])for(let j=0;j<3;j++){
   const k=name==='cyclic'?(j+1)%3:j
   set(prefix+j,name==='empty'?0:s[prefix+k][name==='compatible'?13:4])
  }
 }
 const check=simulate(series,{flip:policy??'local'},20).last
 assert.deepEqual(pole(check),got.state)
 assert.equal(check.verdict||'none',got.status)
 assert.equal(label(-check.out.side,check.out.dest),got.route)
}
for(const name of ['cyclic','empty','compatible'])assert.deepEqual(outcomes[name],outcomes.actual)
assert.notDeepEqual(outcomes.actual,outcomes.dropped)
assert.deepEqual(outcomes.dropped,outcomes.wrongGap)
assert.deepEqual(outcomes.dropped,outcomes.flipOff)
assert.deepEqual(rows.slice(0,5).map(r=>r.verdict),['none','rejected','rejected','unknown','received'])
const tally={received:0,rejected:0}
for(const [k,t] of sim.flips.entries()){
 const frame=sim.frames[t],prior=pole(sim.frames[t-1])
 assert.equal(frame.out.side,-1)
 tally[frame.verdict]++
 const after=hold(pole(frame))
 assert.equal(after.lower,k%2?1:-1)
 const removed=transition(prior,frame.Z,frame.g,null,signature(s,t))
 assert.equal(removed.state.lower,-after.lower)
 // Same-side probe with the normal lower mask explicitly available.
 assert.notEqual(probe(after,{mask:1}),probe(removed.state,{mask:1}))
 if([1,2,70].includes(k))grade('prefix'+(k+1),t,{status:frame.verdict,score:frame.score,route:label(1,frame.out.dest)},pole(frame))
}
assert.deepEqual(tally,{received:54,rejected:17})
// When initial pole is fair and unknown, the two meeting conditions
// yield identical post-hold sign/route distributions.
const hidden=[null,packet(own)].map(due=>[-1,1].map(lower=>{
 const a=transition({upper:1,lower},f.Z,f.g,due,now).state
 const after=hold(a)
 return [after.lower,probe(after,pose(4115))]
}).sort())
assert.deepEqual(hidden[0],hidden[1])
const out=[Object.keys(rows[0]),...rows.map(v=>Object.values(v))].map(a=>a.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file('results.csv'),out)
else assert.equal(out,readFileSync(file('results.csv'),'utf8').replaceAll('\r',''))
console.log(out,tally,'Unknown initial lower pole',hidden)
