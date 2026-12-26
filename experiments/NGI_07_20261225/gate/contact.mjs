// Bench test. Existing 042 spring coupling from write(), actual 043 × 044
// finite panels. No access to pulse labels at the detector.
import {readFileSync,writeFileSync} from 'node:fs'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {gate} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {preparePair,write,standard} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {target} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {encode,frameTicks,decode,countOpen,isOpen} from './pulse.mjs'
import assert from 'node:assert/strict'
const g=JSON.parse(readFileSync(new URL('../../../notebook/043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame({vertices:g.shell,faces:g.faces})
const cfg={...standard(),a:'Z',b:'Z'}
const starts=Array.from({length:4},(_,j)=>preparePair(cfg,[.47+1.1*j,2.3-.58*j,2*j,3*j]))
const bits=8,N=frameTicks(bits)
const out={symbols:256,N,panels:0,minMargin:1,minClearance:1,wrongCount:0}
const stats={}
for(const route of ['gate','spring','gain','blocked'])stats[route]={n:0,hit:0,wrong:0,erased:0,missed:0,falseOpen:0,counts:new Set(),minOpen:100,maxShut:0,first:null}
const sample={}
for(let j=0;j<256;j++){
  const k=Math.PI/2*j/255,s=encode(k)
  const steps=[]
  for(let i=0;i<N;i++){
    const theta=60*(i+.23)/N
    const q=gate(F,s,theta)
    const active=isOpen(s,theta)
    for(const p of q.panels){
      out.panels++
      assert.equal(!!p.count,active)
      assert.equal(p.roots,2*p.count)
      out.minClearance=Math.min(out.minClearance,Math.abs(p.peak))
      for(const a of p.arcs)if(a.active)for(const x of a.cuts)out.minMargin=Math.min(out.minMargin,x.margin)
    }
    steps.push({i,theta,enabled:active})
  }
  const count=steps.filter(t=>t.enabled).length
  if(count!==j+1||count!==countOpen(s,N))out.wrongCount++
  for(const [index,pair] of starts.entries())for(const [route,st] of Object.entries(stats)){
    const plan={steps:route==='blocked'?steps.map(t=>({...t,enabled:false})):steps,stop:N}
    const result=write(pair,{...cfg,route},plan,0,true)
    // The evaluator presents ONLY the receiver fields to the local detector.
    const observations=result.rows.map(r=>r.b).concat([result.b])
    let received=0
    const trace=[]
    for(let t=0;t<N;t++){
      const {v,h}=observations[t],next=observations[t+1]
      const e=next.v-.8*v-.05*next.z+.30*(h-target)
      const open=Math.abs(e)>1e-10
      received+=+open
      const truth=plan.steps[t].enabled
      if(truth)st.minOpen=Math.min(st.minOpen,Math.abs(e))
      else st.maxShut=Math.max(st.maxShut,Math.abs(e))
      st.missed+=+(truth&&!open)
      st.falseOpen+=+(!truth&&open)
      if(j===127&&index===0&&route==='gate')trace.push({t,v,h,newZ:next.z,newV:next.v,e,open,truth})
    }
    const val=decode(received)
    st.n++
    st.counts.add(received)
    if(val===null)st.erased++
    else if(Math.abs(val-k)<1e-12)st.hit++
    else st.wrong++
    if((val===null||Math.abs(val-k)>1e-12)&&!st.first)st.first={index,j,received}
    if(trace.length)Object.assign(sample,{j,k,s,count,received,trace})
  }
}
for(const st of Object.values(stats)){st.counts=Array.from(st.counts).length;if(st.minOpen===100)st.minOpen=null}
const report={...out,stats}
console.log(report)
writeFileSync('contact.json',JSON.stringify(report,null,2)+'\n')
writeFileSync('trace.json',JSON.stringify(sample,null,2)+'\n')
assert.equal(out.wrongCount,0)
assert.equal(stats.gate.hit,1024)
assert.equal(stats.spring.hit,1024)
assert.equal(stats.gain.erased,1024)
assert.equal(stats.blocked.erased,1024)
