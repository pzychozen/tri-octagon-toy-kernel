// Independent measurement check. The ratio and angle come from an offline
// certificate, not a learner. No face is copied, reset, or turned after cue 4.
// A rotation of the candidate input map implements the equivalent readout.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {advance,make,observe,present,scale,aspect,degree,rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const {bank}=JSON.parse(read('../../NGI_05_20261225/continuous/results/design.json'))
const [header,...rows]=read('./frontier.csv').trim().split(/\r?\n/).map(r=>r.split(','))
const batches=new Map()
for(const row of rows) {
  const z=Object.fromEntries(header.map((k,i)=>[k,row[i]]))
  const key=z.group+':'+z.code
  if(!batches.has(key))batches.set(key,[])
  batches.get(key).push(z)
}
assert.equal(batches.size,512)
const dot=([x,y],[a,b])=>x*a+y*b
const cross=([x,y],[a,b])=>x*b-y*a
const {atan2,hypot,abs,sqrt,max,min}=Math
const measured=['group,code,X,Y,Xprime,Yprime']
const summary={histories:0,requests:0,largestMidpointError:0,largestDrift:0,
  largestGainError:0,largestCapExcess:0,smallestAbsReal:Infinity,checked:{},examples:[]}
function mat([X,Y],r,d,a,b,bearing) {
  // Direct construction in the response frame. The chosen unit C is the
  // first basis vector and both target real parts are fixed by a,b.
  const t=cross(X,Y),s=Math.sign(t)*sqrt(1-d*d),v=(b-a*d)/s
  assert(abs(hypot(a,v)-1)<1e-8)
  const rotation=bearing-atan2(v,a), k=sqrt(t/(r*s))
  return [[1,0],[0,1]].map(w=>{
    const x=cross(w,Y)/t,y=cross(X,w)/t
    return rotate([k*(x*r+y*d),k*y*s],rotation)
  })
}
for(const list of batches.values()) {
  const {group,code}=list[0],trial=bank[group],{axes}=trial
  const labels=axes.map((_,i)=>1-2*(code>>i&1))
  const state=make('arc',trial.row,trial.bearing)
  for(const [i,{k,t}] of trial.lessons.entries()) {
    const z=scale(axes[k],t),o=observe(state,z)
    const write=present(state,z,o,o.response!==Math.sign(t)*labels[k],false)
    assert(!write.reject)
    advance(state,1)
    if(i%2)advance(state,4096)
  }
  const pre=axes.map(w=>observe(state,w))
  assert.deepEqual(pre.map(o=>o.response),labels)
  measured.push([group,code,...pre.map(o=>o.gain)].join(','))
  const bearing=atan2(pre[0].i,pre[0].r)+atan2(axes[0][1],axes[0][0])
  advance(state,4096)
  const post=axes.map(w=>observe(state,w))
  summary.histories++
  summary.largestDrift=max(summary.largestDrift,...post.map((o,i)=>abs(o.gain-pre[i].gain)))
  for(const z of list) {
    const j=+(z.edit==='Y'), target=pre.map((o,i)=>i===j?-o.gain:o.gain)
    summary.largestMidpointError=max(summary.largestMidpointError,abs(z.a-target[0]),abs(z.b-target[1]))
    if(z.guard==='plain')summary.requests++
    if(+z.feasible===0)continue
    for(const B of [3,9,Infinity]) {
      if(B<Infinity&&!+z['any'+B])continue
      const r=B===Infinity?+z.replay_r:+z['r'+B]
      const d=B===Infinity?(+z.alternate>0&&+z.alternate<+z.supplementary-1e-10?+z.alternate_d:.5):+z['d'+B]
      const T=mat(axes,r,d,+z.a,+z.b,bearing)
      const k=aspect(T)
      summary.largestCapExcess=max(summary.largestCapExcess,k-B)
      const view={pair:state.pair,T}
      const hit=axes.map((w,i)=>{
        const guard=z.guard==='all5'||(z.guard==='kept5'&&i!==j)||(z.guard==='later5'&&i>=2)
        for(const angle of guard?[-5,5]:[]){
          const edge=observe(view,rotate(w,angle*degree))
          assert.equal(edge.response,Math.sign(target[i]))
          summary.smallestAbsReal=min(summary.smallestAbsReal,abs(edge.r))
        }
        const o=observe(view,w)
        assert.equal(o.response,Math.sign(target[i]))
        summary.smallestAbsReal=min(summary.smallestAbsReal,abs(o.r))
        return o.gain
      })
      summary.largestGainError=max(summary.largestGainError,...hit.slice(0,2).map((x,i)=>abs(x-target[i])))
      const name=z.guard+'_'+B
      summary.checked[name]=(summary.checked[name]??0)+1
      if((group==='6'&&code==='1'&&j===1&&B===3||group==='0'&&code==='7'&&j===0&&B===9)&&z.guard==='plain')
        summary.examples.push({group:+group,code:+code,edit:z.edit,cap:B,r,d,aspect:k,pre:pre.map(o=>o.gain),post:hit})
    }
  }
}
assert(summary.largestMidpointError<1e-10&&summary.largestGainError<1e-9)
assert(summary.largestCapExcess<1e-9&&summary.smallestAbsReal>1e-10)
assert(summary.requests===1024)
writeFileSync(new URL('./measured.csv',import.meta.url),measured.join('\n')+'\n')
writeFileSync(new URL('./measurement.json',import.meta.url),JSON.stringify(summary,null,2)+'\n')
console.log(JSON.stringify(summary,null,2))
