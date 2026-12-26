// Angle and time are separated by the measured contact clock's nonlinear inverse.
import {G,C,label,zero,list,arcs} from '../NGI_13_20261226/common.mjs'
import {probe} from './geometry.mjs'
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
const c=arcs[0].center/G.rad,offset=180-2*c
const minutes=(w,t)=>360*C.time(G.mod(t)*G.rad,w)
const groups=(w,s)=>{
 const ordered=[...arcs.map(a=>a.center/G.rad),...arcs.map(a=>G.mod(-a.center/G.rad-s))].sort((a,b)=>a-b)
 const gaps=a=>a.map((x,j)=>G.mod(a[(j+1)%a.length]-x))
 const deg=gaps(ordered),tick=gaps(ordered.map(t=>minutes(w,t)))
 if(s===offset)assert(deg.every(d=>Math.abs(d-60)<1e-9))
 const width=arcs[0].width/G.rad
 assert(Math.min(...deg)>width)
 const l=list(360,i=>C.phase((i+.5)/360,w)/G.rad)
 const y=a=>probe(G.sites(a,.885),[4,11,7,24]).v
 const low=l.map(y),phys=l.map(t=>y(t+s)),delay=l.map((_,i)=>low[(i+30)%360])
 return {degrees:s,gaps:deg,tickGaps:tick,angleVs30Ticks:phys.filter((x,j)=>x!==delay[j]).length}
}
const rows=list(7,k=>{
 const w=k===6?zero:label(k%3).map(x=>k<3?-x:x)
 return {k,thirty:groups(w,30),uniformCenters:groups(w,offset)}
})
assert.equal(rows[6].thirty.angleVs30Ticks,0)
const text=JSON.stringify({firstCenter:c,offset,width:arcs[0].width/G.rad,rows},null,2)+'\n'
const file=new URL('spacing.json',import.meta.url)
if(process.argv.includes('--check'))assert.equal(text,readFileSync(file,'utf8').replaceAll('\r',''))
else writeFileSync(file,text)
console.log('Offset for equal angular spacing',offset,'mismatches versus 30 ticks',rows.map(r=>r.thirty.angleVs30Ticks))
