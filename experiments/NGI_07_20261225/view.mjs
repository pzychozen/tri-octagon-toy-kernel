import {readFileSync,writeFileSync} from 'node:fs'
import {designs} from '../NGI_06_20261225/study.mjs'
import {start,observe,advanceAll,lesson} from './clock.mjs'
import {scale} from '../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P,target} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {supports} from '../../notebook/TriOcta_Lab/web/inner-gate.js'
import {encode,frameTicks} from './gate/pulse.mjs'
import assert from 'node:assert/strict'
const d=designs(false).find(d=>d.group===0&&d.code===7)
const s=start([d.b.row,d.b.bearing,d.inside,.271],{})
for(const [i,{k,t}] of d.b.lessons.entries()){
 const z=scale(d.b.axes[k],t)
 assert(lesson(s,z,observe(s,z).response!==Math.sign(t)*d.labels[k],i,{mix:.5}))
 advanceAll(s,i%2?4097:1)
}
// In clamped spring-only mode the donor and z are independent of the spring.
// Precompute these two drives, then integrate h and v locally in the page.
const {h,v}=s.pair[0],drives=[]
for(let t=0;t<frameTicks(8,3);t++){
 const p=P.gate(s.inner[0].h)
 advanceAll(s,1)
 drives.push([p,s.pair[0].z])
}
const grid=[1,2,3].map(space=>{
 const n=frameTicks(8,space)
 const thresholds=Array.from({length:n},(_,i)=>2+4*Math.sqrt(3)*Math.max(...supports(1,60*(i+.23)/n)))
 const scales=Array.from({length:256},(_,i)=>encode(i*Math.PI/510,8,space))
 return {thresholds,scales}
})
const html=readFileSync('view.template','utf8').replace('EXPERIMENT',JSON.stringify({h,v,target,drives,grid}))
writeFileSync('Gate_duration.html',html)
