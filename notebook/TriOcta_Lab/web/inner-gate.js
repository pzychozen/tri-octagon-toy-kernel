// 043 x 044. Normalized to the current outer width. Points are shell-local.
import {arc,flags,finiteMargin,turn,ratio,phaseFor,rad} from './cube-math.js'
export const lower=2*(Math.SQRT2-1),upper=4/(1+Math.sqrt(10))
export const triple=2*(3+Math.SQRT2)/9
export const tripleAngle=Math.atan((1-2*(11-6*Math.SQRT2)/7)/Math.sqrt(3))/rad
export const mod=(x,k=360)=>(x%k+k)%k
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const sign=(v,j)=>v&(1<<j)?-1:1
const tol=1e-12, quarter=Math.PI/4
export function pose(F,s,theta){
  return {axes:F.basis.map(e=>turn(e,theta)),r:s*Math.sqrt(6)/8*ratio(theta)}
}
export function panelArcs(F,L,panel){
  const P=F.panels[panel],pr=L.axes.map(e=>dot(e,P.n)*L.r)
  return flags.map(f=>{
    const d=3-f.j-f.k
    const A=pr[f.j]*sign(f.v,f.j)*Math.sqrt(2/3),B=pr[d]*sign(f.v,d)*Math.sqrt(2/3)
    const C=pr[f.k]*sign(f.v,f.k)/Math.sqrt(3)-P.dist
    const peak=Math.atan2(B,A),amp=Math.hypot(A,B)
    // Endpoints are strictly inside for s < 1. An interior maximum is necessary.
    const t=Math.max(-quarter,Math.min(quarter,peak))
    const gap=C+A*Math.cos(t)+B*Math.sin(t)
    const active=gap>tol,tangent=Math.abs(gap)<=tol
    const cuts=[]
    if(active||tangent){
      const delta=Math.acos(Math.max(-1,Math.min(1,-C/amp)))
      for(const a of tangent?[peak]:[peak+delta,peak-delta]){
        const u=.5-a/(2*quarter)
        if(u<0||u>1)continue
        const point=arc(L,f,u),margin=finiteMargin(P,point,1)
        if(margin>=-tol)cuts.push({u,point,margin})
      }
    }
    return {id:f.id,partner:f.rev,start:f.v,end:f.end,
      circle:(sign(f.v,f.k)>0?'+':'−')+'XYZ'[f.k],gap,active,tangent,cuts}
  })
}
export function gate(F,s,theta){
  const inner=pose(F,s,theta)
  const panels=F.panels.map((_,j)=>{
    const arcs=panelArcs(F,inner,j),active=arcs.filter(a=>a.active).map(a=>a.id)
    return {panel:j,arcs,active,count:active.length,tangent:arcs.filter(a=>a.tangent).map(a=>a.id),
      roots:arcs.reduce((sum,a)=>sum+(a.active?a.cuts.length:0),0),peak:Math.max(...arcs.map(a=>a.gap))}
  })
  return {theta,s,inner,panels,wireGap:(s-1)*F.d}
}
export function handoff(F,p,theta){
  const center=60*Math.min(5,Math.floor(theta/60))+30
  const pair=panelArcs(F,pose(F,.84,center),p).filter(a=>a.active)
  const earlier=panelArcs(F,pose(F,.84,center-1),p)
  return pair.sort((a,b)=>earlier[b.id].gap-earlier[a.id].gap).map(a=>a.id)
}
// Independent analytic supports, ordered as increasing, increasing and decreasing
// functions of angle from 0 to 30 degrees. Strictly positive counts one arc per circle.
export function supports(s,theta){
  const t=(1-Math.sqrt(3)*Math.tan(Math.abs(mod(theta+30,60)-30)*rad))/2
  return [1+Math.SQRT2*Math.hypot(t,1-t),
    1-t+Math.SQRT2*Math.hypot(1,t),t+Math.SQRT2*Math.hypot(1,1-t)].map(b=>(s*b-2)/(4*Math.sqrt(3)))
}
export function intervals(s){
  const ends=[0,30]
  for(const i of [0,1,2]){
    let a=0,b=30
    const left=supports(s,a)[i],right=supports(s,b)[i]
    if(left*right>=0||Math.min(Math.abs(left),Math.abs(right))<1e-15)continue
    for(let j=0;j<55;j++){
      const x=(a+b)/2
      if(supports(s,x)[i]*left>0)a=x
      else b=x
    }
    ends.push((a+b)/2)
  }
  ends.sort((a,b)=>a-b)
  const weights=[0,0,0,0],easedWeights=[0,0,0,0],segments=[]
  for(let i=1;i<ends.length;i++){
    const a=ends[i-1],b=ends[i],count=supports(s,(a+b)/2).filter(v=>v>tol).length
    if(b-a<1e-12)continue
    weights[count]+=(b-a)/30
    easedWeights[count]+=((b===30?30:phaseFor(b))-(a===0?0:phaseFor(a)))/30
    segments.push({from:a,to:b,count},{from:60-b,to:60-a,count})
  }
  const coverage=s<=lower?0:s>=upper?1:1-weights[0],easedCoverage=s<=lower?0:s>=upper?1:1-easedWeights[0]
  const entry=segments.find(x=>x.count>0)?.from??null
  return {weights,easedWeights,coverage,easedCoverage,entry,
    segments:segments.sort((a,b)=>a.from-b.from),peak:Math.max(...supports(s,30)),minimum:Math.max(...supports(s,0)),
    state:s<lower?'Closed':s===lower?'Tangency only':s<upper?'Six windows':s===upper?'Six instant touches':'Always open'}
}
export function grid(F,s,n,offset,direction=1){
  const histogram=[0,0,0,0],events=[]
  for(let i=0;i<n;i++){
    const theta=mod(offset+direction*i*360/n)
    const g=gate(F,s,theta)
    const c=g.panels[0].count
    histogram[c]++
    events.push({theta,ids:g.panels.map(p=>p.active),touch:g.panels.map(p=>p.tangent)})
  }
  return {n,offset,direction,histogram,events,open:1-histogram[0]/n,mean:histogram.reduce((a,x,i)=>a+x*i,0)/n}
}
export function spinReadout(F,s,theta,p){
  const g=gate(F,s,theta),q=g.panels[p],tie=Math.abs(mod(theta,60)-30)<1e-9
  return {theta,peak:q.peak,open:+!!q.count,count:q.count,ids:q.active,
    contact:tie?0:Math.cos(3*theta*rad)>0?1:-1,size:ratio(theta)}
}
export function gateCoefficients(D){
  if(D===0||D===1)return {dc:D,m6:0,m12:0}
  return {dc:D,m6:-Math.sin(Math.PI*D)/Math.PI,m12:Math.sin(2*Math.PI*D)/(2*Math.PI)}
}
