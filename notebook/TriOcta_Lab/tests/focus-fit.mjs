import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {fit,sphereRadius,panelDistance} from '../web/focus-fit.js'
import {frame,finiteMargin} from '../web/cube-math.js'

const mesh=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame({vertices:mesh.shell,faces:mesh.faces})
const near=(x,y,eps=1e-12)=>assert(Math.abs(x-y)<eps,x+' vs '+y)
near(F.d,panelDistance)
near(Math.max(...mesh.shell.map(v=>Math.hypot(...v))),sphereRadius)
// The waist reaches the finite middle of every octagon at the plane-fit limit.
for(const p of F.panels){
  const touch=p.n.map(x=>x*panelDistance)
  near(p.dist,panelDistance)
  near(finiteMargin(p,touch),.5)
}

const base={R:.41,a:.06,H:.35,r:.125,b:.08,q:0,g:0}
const calc=x=>fit({...base,...x})
const t=calc({})
assert(t.valid&&t.clear&&t.fits)
near(t.slope,1)
near(t.halfAngle,45)
near(t.waistZ,.0625)
near(t.waistRho,.0625)
near(t.waistMargin,.125/Math.SQRT2-.08)
near(t.endMargin,0)
near(t.sphereMargin,sphereRadius-Math.hypot(.41,.35)-.06)
assert(t.endPlaneMargin<0)
assert(calc({b:.125/Math.SQRT2}).clear)
const maxB=panelDistance*(Math.SQRT2-1),optimalR=panelDistance-maxB
const touching=calc({r:optimalR,b:maxB})
near(touching.shellMargin,0)
near(touching.waistMargin,0)
assert(touching.fits&&touching.waistZ>0&&touching.waistZ<base.H)
assert(!calc({r:optimalR,b:maxB+1e-7}).fits)
assert(!calc({b:.125/Math.SQRT2+1e-7}).clear)
assert(calc({b:.09}).coreMargin>0&&!calc({b:.09}).clear)
assert(calc({q:.061}).coreMargin<0)
assert(calc({H:.05}).endPairMargin<0)
assert(calc({R:.17,a:.08,H:.09}).waistEndMargin<0)
assert(calc({r:.25,b:.05}).shellMargin<0)
assert(calc({R:.55}).sphereMargin<0)
near(calc({g:.25,r:.025,b:.01,q:.005}).waistZ,.25)
near(calc({r:.8}).waistZ,.35)
assert(calc({a:0,b:0}).valid)
for(const d of [{b:.125},{R:.06},{q:.36},{q:-.1},{g:-.1},{g:.35},{a:-.1},{b:-.1},{H:NaN},{H:Infinity}]){
  const v=calc(d)
  assert(!v.valid&&!v.clear&&!v.fits)
}

// Independent scalar minimization on the finite meridian, without the projection formula.
function minimum(fn){
  let l=0,h=1
  for(let k=0;k<78;k++){
    const a=l+(h-l)/3,b=h-(h-l)/3
    if(fn(a)<fn(b))h=b
    else l=a
  }
  return Math.min(fn(0),fn(1),fn((l+h)/2))
}
let state=240805
const u=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296)
const N=4096,counts={tip:0,side:0,rim:0}
let worst=0
for(let k=0;k<N;k++){
  const R=.06+.46*u(),a=R*.45*u(),H=.02+.56*u(),r=.01+.4*u(),b=r*.97*u(),q=.75*(R-a)*u(),g=.95*H*u()
  const result=fit({R,a,H,r,b,q,g})
  assert(result.valid)
  const distance=(radius,height)=>minimum(t=>Math.hypot((1-t)*q+t*(R-a)-radius,(1-t)*g+t*H-height))
  const ref=distance(r,0)-b
  near(result.waistMargin,ref)
  near(result.endMargin,distance(R,H)-a)
  worst=Math.max(worst,Math.abs(ref-result.waistMargin))
  const caseName=Math.abs(result.waistZ-g)<1e-12?'tip':Math.abs(result.waistZ-H)<1e-12?'rim':'side'
  counts[caseName]++
  // Rotate a point on the end tube to the farthest point of the reference sphere.
  const angle=Math.atan2(H,R)
  const maxRadius=Math.hypot(R+a*Math.cos(angle),H+a*Math.sin(angle))
  near(result.sphereMargin,sphereRadius-Math.max(maxRadius,r+b))
  assert.equal(result.clear,Math.min(ref,r-b-q,Math.hypot(R-r,H)-a-b,2*(H-a))>=-1e-12)
}
assert(Object.values(counts).every(n=>n>0))
console.log('Focus geometry checks', {N,counts,worst,sphereRadius,panelDistance})
