// 047 • Two complete 043 contact observers. Local degrees, unit shell width.
// These are angular opportunities. A route, packet, pole or traversal is an
// additional operation. All three panels have the same opening predicate.
import {supports,mod,intervals,lower,upper} from './inner-gate.js'
import {ratio} from './cube-math.js'

export const joinScale=(1+Math.sqrt(3))/3
const eps=1e-12

function end(angle,scale,gain){
  const effective=scale*gain/ratio(angle)
  const values=supports(effective,angle),peak=Math.max(...values)
  const count=values.filter(x=>x>eps).length,open=count>0
  return {angle,open,mask:open?7:0,count,peak,clearance:-peak,gain,effective}
}
export function gatePair(theta,scale=.84,offset=30,reverse=true,shared=false){
  const a=mod(theta),b=mod(offset+(reverse?-a:a))
  // A single fitted inner radius must respect both wire bounds. Independent
  // fits let each observer follow its own 043 breathing gain.
  const ga=ratio(a),gb=ratio(b),common=Math.min(ga,gb)
  const lower=end(a,scale,shared?common:ga)
  const upper=end(b,scale,shared?common:gb)
  const mask=+lower.open+2*(+upper.open)
  return {lower,upper,mask,any:mask!==0,both:mask===3}
}

// Integrated angular fractions for the independent fits. Each end has a
// single centered interval per 60° sector. Boundaries do not affect lengths.
// windows is the number of open components on the circle, 1 if continuous.
export function gateStats(scale=.84,offset=30,reverse=true){
  const entry=scale<=lower?30:scale>=upper?0:intervals(scale).entry
  const half=30-entry,edges=[0,360]
  for(let k=0;k<6;k++)for(const mid of [30,30+(reverse?offset:-offset)])
    for(const sign of [-1,1])edges.push(mod(mid+k*60+sign*half))
  const points=edges.sort((a,b)=>a-b).filter((x,i,a)=>!i||x-a[i-1]>1e-10)
  const segments=[],size=[0,0,0,0]
  let windows=0
  for(let i=1;i<points.length;i++){
    const from=points[i-1],to=points[i],mask=gatePair((from+to)/2,scale,offset,reverse).mask
    size[mask]+=(to-from)/360
    if(mask&&!gatePair(from,scale,offset,reverse).any)windows++
    const prev=segments.at(-1)
    if(prev&&prev.mask===mask&&gatePair(from,scale,offset,reverse).mask===mask)prev.to=to
    else segments.push({from,to,mask})
  }
  const clamp=x=>x<1e-14?0:x>1-1e-14?1:x
  const union=clamp(1-size[0])
  if(windows===0&&union>eps)windows=1
  return {lower:clamp(size[1]+size[3]),upper:clamp(size[2]+size[3]),
    union,both:clamp(size[3]),windows,segments}
}
