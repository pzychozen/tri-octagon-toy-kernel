// Run only the inspected arithmetic excerpts of the pinned JSX. No UI or imports.
import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const raw=readFileSync(new URL('originals/rtm_exploration(1).jsx',import.meta.url))
assert.equal(createHash('sha256').update(raw).digest('hex'),'a3798795995eb3ea725c8b7a9134a84b15e43b7356095945f02d0f57e14591fc')
const lines=raw.toString().split(/\r?\n/)
const excerpt=[[6,48],[870,994],[1036,1343]].map(([a,b])=>lines.slice(a-1,b).join('\n')).join('\n')
const {f_rtm:f,f_rtm_deriv:df,findLockPoints,simulateCollapse,regularityScan,simulateVorticity,spectralDeriv,spectralHilbert,simulateSRGEvolution,simulatePlasticityScan,simulateRSBPhaseScan}=Function('"use strict";\n'+excerpt+'\nreturn {f_rtm,f_rtm_deriv,findLockPoints,simulateCollapse,regularityScan,simulateVorticity,spectralDeriv,spectralHilbert,simulateSRGEvolution,simulatePlasticityScan,simulateRSBPhaseScan}')()
const A=Math.PI,B=Math.E
const y=(A-1+Math.sqrt((A-1)**2-4*(B-A-1)))/2
const x=(y+Math.sqrt(y*y-4))/2
const fixed=[1/x,1,x].map(x=>({x,image:f(x,A,B),slope:df(x,A,B)}))
assert(fixed.every(p=>Math.abs(p.x-p.image)<1e-12))
const locks=findLockPoints(A,B)
const collapse=[0,.5,.95].map(eta=>({eta,lastSaved:simulateCollapse(eta,1,.01,36,.001).at(-1)}))
const gammas=[]
for(let i=-2;i<=1.5;i+=.2)gammas.push(10**i)
const scan=regularityScan(gammas,.95,.01,20,.002,30).map(({gamma,survival})=>({gamma,count:Math.round(30*survival)}))
const compare=[0,.95].map(eta=>({eta,counts:regularityScan([1],eta,.01,40,.002,30)[0].survival*30}))
const vorticity=['clm','degregorio','viscous'].map(model=>({model,last:simulateVorticity(model,64,.4,800).maxHistory.at(-1)}))
const sample=Array.from({length:64},(_,i)=>Math.sin(2*Math.PI*i/64))
const sineTest={d_at_zero:spectralDeriv(sample,64,Math.PI)[0],h_at_zero:spectralHilbert(sample,64)[0]}
const srg=g=>simulateSRGEvolution(300,.618,2*Math.PI/3,2*Math.PI*.244,.15,g)
const a=srg(0),b=srg(.8)
const maxRefuDiff=Math.max(...a.map((p,i)=>Math.max(...['P0','P1','P2','hel','coreProj'].map(k=>Math.abs(p[k]-b[i][k])))))
const gs=[]
for(let g=.3;g<=1.2;g+=.02)gs.push(g)
const plastic=simulatePlasticityScan(gs,.003,5000,8)
const plasticity={n:gs.length,maxMeanLast:Math.max(...plastic.map(r=>r.meanPlasticTime)),maxMeanPeak:Math.max(...plastic.map(r=>r.meanVrecMax)),survivalMin:Math.min(...plastic.map(r=>r.survivalRate))}
const rsb=simulateRSBPhaseScan([0,.02,.1,.2,.3,.4,.5],8,200,8)
assert.equal(locks.length,0)
assert.equal(scan.reduce((s,v)=>s+v.count,0),539)
assert(maxRefuDiff<1e-12)
assert.equal(plasticity.maxMeanLast,0)
assert(Math.abs(sineTest.d_at_zero+2)<1e-12)
assert(Math.abs(sineTest.h_at_zero-1)<1e-12)
for(const x0 of [.002,.1,.9,1.1,3,200]){
  let u=x0
  for(let n=0;n<100;n++){
    assert(Math.abs(f(u,A,B)*f(1/u,A,B)-1)<1e-12)
    u=f(u,A,B)
  }
  assert(Math.abs(u-(x0>1?x:1/x))<1e-12)
}
const out={locks,fixed,collapse,scan,compare,vorticity,sineTest,maxRefuDiff,plasticity,rsb}
console.log(JSON.stringify(out))
writeFileSync(new URL('explorer_checks.json',import.meta.url),JSON.stringify(out,null,2)+'\n')
