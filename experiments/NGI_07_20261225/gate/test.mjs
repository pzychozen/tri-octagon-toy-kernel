import {encode,transmit,decode,frameTicks,countOpen,isOpen} from './pulse.mjs'
import {intervals,supports} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {eased} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const H=Math.PI/2,tests=[]
for(const bits of [4,8,12]){
  const n=2**bits
  for(const spacing of [1,2,3]){
    const ticks=frameTicks(bits,spacing)
    const t={bits,spacing,ticks,pass:0,slipWrong:0,slipDetected:0,maxDutyError:0,scaleMin:encode(0,bits,spacing),scaleMax:encode(H,bits,spacing),minPitch:1}
    let previous=0
    for(let j=0;j<n;j++){
      const k=H*j/(n-1),s=encode(k,bits,spacing),out=transmit(k,bits,{spacing})
      assert.equal(out.k,k)
      t.pass++
      t.minPitch=Math.min(t.minPitch,s-previous)
      previous=s
      t.maxDutyError=Math.max(t.maxDutyError,Math.abs(intervals(s).coverage-(j+1)*spacing/ticks))
      for(const e of [1,-1]){
        if(decode(out.count+e,bits,spacing)===null)t.slipDetected++
        else t.slipWrong++
      }
    }
    tests.push(t)
  }
}
const perturb={}
const bits=8,N=frameTicks(bits)
const cases={fixed:s=>.84,round2:s=>Math.round(s*100)/100,round3:s=>Math.round(s*1e3)/1e3,round4:s=>Math.round(s*1e4)/1e4,
  round5:s=>Math.round(s*1e5)/1e5,drift1e4:s=>s+.0001,tangent:s=>s,ease:s=>s,calibrated:s=>s}
for(const [name,law] of Object.entries(cases)){
  const out={good:0,wrong:0,erased:0,pulses:0,first:null},counts=new Set()
  for(let j=0;j<256;j++){
    const k=H*j/255,theta=eased(30*(1-(j+1)/N))
    const s=name==='calibrated'?2/(2+4*Math.sqrt(3)*Math.max(...supports(1,theta))):law(encode(k))
    const n=(name==='ease'||name==='calibrated')?Array.from({length:N},(_,i)=>+isOpen(s,eased(60*(i+.23)/N))).reduce((a,b)=>a+b):countOpen(s,N,name==='tangent'?0:.23)
    counts.add(n)
    if(n===j+1)out.good++
    else {
      if(!out.first)out.first={j,s,n}
      if(decode(n)===null)out.erased++
      else out.wrong++
    }
  }
  out.pulses=counts.size
  perturb[name]=out
}
console.log(tests[1],perturb)
writeFileSync('timing.json',JSON.stringify({tests,perturb},null,2)+'\n')
