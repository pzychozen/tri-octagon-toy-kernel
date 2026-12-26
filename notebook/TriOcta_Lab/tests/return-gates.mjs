// Run with Node 24. --write updates only 047_Torus_Return/gates.json.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {frame,ratio} from '../web/cube-math.js'
import {gate,intervals,lower,upper} from '../web/inner-gate.js'
import {gatePair,gateStats,joinScale} from '../web/return-gates.js'

const archive=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame({vertices:archive.shell,faces:archive.faces})
const nearly=(x,y,tol=1e-10)=>assert.ok(Math.abs(x-y)<tol,x+' vs '+y)
const check={panels:0,arcs:0,finiteCuts:0}
for(const s of [.78,lower,.84,.9,joinScale,.92,upper,.99]){
  for(const delta of [0,17,30]){
    const S=gateStats(s,delta)
    nearly(S.lower,intervals(s).coverage)
    nearly(S.upper,S.lower)
    nearly(S.lower+S.upper,S.both+S.union)
    nearly(S.union,gateStats(s,delta,false).union)
    // Overlap of two equal intervals on a circle with circumference 60°.
    const width=S.lower*60
    nearly(S.both,(Math.max(0,width-delta)+Math.max(0,width-(60-delta)))/60)
    for(const x of S.segments){
      assert.equal(x.mask,gatePair((x.from+x.to)/2,s,delta).mask)
    }
    for(let i=0;i<720;i++){
      const angle=i/2,rev=i%2===0
      for(const shared of [false,true]){
        const a=angle,b=delta+(rev?-angle:angle)
        const r=gatePair(angle,s,delta,rev,shared)
        if(shared&&delta===30&&s<=joinScale)assert(!r.any)
        if(!shared&&delta===30){
          assert.equal(r.mask,gatePair(angle,s,delta,!rev).mask)
          if(s>joinScale)assert(r.any)
          else assert(!r.both)
        }
        for(const [side,theta] of [[r.lower,a],[r.upper,b]]){
          // Re-evaluate all directed arcs, verify actual cuts against the finite mesh.
          const gain=shared?Math.min(ratio(a),ratio(b)):ratio(theta)
          const G=gate(F,s*gain/ratio(theta),theta)
          nearly(side.gain,gain)
          for(const panel of G.panels){
            check.panels++;check.arcs+=panel.arcs.length
            assert.equal(side.count,panel.count)
            assert.equal(side.open,panel.count>0)
            assert.equal(side.mask,panel.count>0?7:0)
            nearly(side.clearance,-panel.peak)
            assert.equal(panel.roots,panel.count*2)
            for(const arc of panel.arcs)if(arc.active){
              for(const c of arc.cuts){assert(c.margin>0);check.finiteCuts++}
            }
          }
        }
      }
    }
  }
}

const alias=(steps,phase)=>{
  const counts=[0,0,0,0]
  for(let i=0;i<steps;i++)counts[gatePair(i*360/steps+phase).mask]++
  return {steps,phase,closed:counts[0],lowerOnly:counts[1],upperOnly:counts[2],both:counts[3]}
}
assert.deepEqual(alias(12,0),{steps:12,phase:0,closed:0,lowerOnly:6,upperOnly:6,both:0})
assert.equal(alias(12,15).closed,12)
assert.equal(gateStats(.84,0).windows,6)
assert.equal(gateStats(.84,30).windows,12)
assert.equal(gateStats(.78,30).windows,0)
assert.equal(gateStats(joinScale,30).windows,12)
assert.equal(gateStats(.92,30).windows,1)
assert.equal(gatePair(15,joinScale).mask,0)
assert.equal(gatePair(15,joinScale+1e-6).mask,3)
assert.equal(gatePair(15,joinScale+1e-6,30,true,true).mask,3)
const clipped=[]
for(const theta of [28.5,30,31.5,88.5,90,91.5]){
  const p=gate(F,.84,theta).panels[0]
  const arcs=p.arcs.filter(a=>a.active).map(a=>({id:a.id,z:a.cuts.map(c=>+c.point[2].toFixed(7))}))
  clipped.push({theta,arcs})
}
assert(clipped[0].arcs[0].z.every(z=>z>0))
assert(clipped[2].arcs[0].z.every(z=>z<0))
const studies=[]
for(const scale of [.78,.84,.90,joinScale,.92,.99])for(const offset of [0,30]){
  const {segments,...coverage}=gateStats(scale,offset)
  let common=0
  for(let i=0;i<36000;i++)common+=+gatePair((i+.5)/100,scale,offset,true,true).any
  studies.push({scale,offset,...coverage,commonHits36000:common})
}
const result={check,studies,clipped,alias:[alias(12,0),alias(12,15),alias(60,0),alias(60,3),alias(360,0),alias(360,.5)]}
const file=new URL('../../047_Torus_Return/gates.json',import.meta.url)
if(process.argv.includes('--write'))writeFileSync(file,JSON.stringify(result,null,2)+'\n')
else assert.deepEqual(JSON.parse(readFileSync(file)),result)
console.log(check)
console.table(studies)
console.table(result.alias)
