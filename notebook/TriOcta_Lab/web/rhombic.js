(function(){
"use strict";
const M=(()=>{
// Research 043 • static folded mesh and independently labelled spherical attachment.
// All points here are in the shell frame. A common world turn belongs to the renderer.
const I=[0,1,2], V=[0,1,2,3,4,5,6,7], rad=Math.PI/180
const sign=(v,j)=>1-2*((v>>j)&1), tol=1e-10
const parity=v=>sign(v,0)*sign(v,1)*sign(v,2)
const add=(a,b)=>a.map((x,i)=>x+b[i]), mul=(a,s)=>a.map(x=>x*s)
const sub=(a,b)=>add(a,mul(b,-1)), dot=(a,b)=>a.reduce((n,x,i)=>n+x*b[i],0)
const unit=a=>mul(a,1/Math.hypot(...a))
const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a]
function turn([x,y,z],deg){
  const a=rad*deg,c=Math.cos(a),s=Math.sin(a)
  return [c*x-s*y,s*x+c*y,z]
}
const pairs=V.flatMap(a=>V.filter(b=>a<b).map(b=>[a,b]))
const wires=pairs.filter(([a,b])=>[1,2,4].includes(a^b))
const tetra=pairs.filter(([a,b])=>parity(a)===parity(b))
const P=V.map(v=>I.map(j=>sign(v,j)))
const gray=V.map(k=>k^(k>>1))
const flags=I.flatMap(j=>V.map(v=>{
  const d=I.find(i=>i!==j && sign(v,j)*cross(P[v],P[v^(1<<i)])[j]>0)
  const k=3-j-d, end=v^(1<<d), slot=gray.indexOf(v)
  return {id:8*j+v,j,v,end,rev:8*k+end,k,slot,angle:(120*j+45*slot)%360}
}))
const links=flags.filter(f=>f.id<f.rev).map(f=>[f.id,f.rev])
const triangles=V.flatMap(v=>I.map(j=>[8*j+v,8*((j+1)%3)+v]))
function frame({vertices,faces}){
  const panels=faces.map(ids=>{
    const pts=ids.map(i=>vertices[i])
    const center=mul(pts.reduce(add),1/pts.length), n=unit(center)
    // Orient each in-plane half-space toward the panel interior, independent of winding.
    const sides=pts.map((a,i)=>{
      const b=pts[(i+1)%pts.length], q=unit(cross(n,sub(b,a)))
      const inward=mul(q,Math.sign(dot(q,sub(center,a))))
      return {inward,offset:dot(inward,a)}
    })
    return {pts,n,sides,dist:dot(n,center)}
  })
  const basis=panels.map(({n})=>add(mul(n,Math.sqrt(2/3)),[0,0,1/Math.sqrt(3)]))
  if(panels.length!==3 || panels.some(p=>p.sides.length!==8||Math.abs(p.dist-Math.sqrt(3)/6)>tol)
      || Math.abs(dot(cross(...basis),basis[2])-1)>tol)throw Error('Unexpected shell width or panel order')
  return {panels,basis,d:panels[0].dist}
}
function finiteMargin(panel,p,width=1){
  return Math.min(...panel.sides.map(s=>dot(s.inward,p)-width*s.offset))
}
function ratio(theta){
  const delta=theta-60*Math.floor((theta+30)/60)
  return 1/Math.cos(delta*rad)
}
// Optional playback timing. Ease through the slope changes in the exact fit.
const eased=p=>p+30/Math.PI*Math.sin(Math.PI*p/30)
function phaseFor(theta){
  let a=theta-10,b=theta+10
  for(let i=0;i<50;i++){
    const p=(a+b)/2
    if(eased(p)<theta)a=p
    else b=p
  }
  return (a+b)/2
}
function sizes(d,fit,s,theta,share=0){
  const gain=fit==='contact'?ratio(theta):1
  const width=gain**(-share) // optional redistribution of scale, r/w stays exact
  const radius={nested:s*d,paired:d,contact:width*Math.sqrt(6)/8*gain,square:1/Math.sqrt(2)}[fit]
  return {width,radius,gain}
}
function inspect(panel,points,width,axes,radius,contact){
  const plane=width*panel.dist
  const residual=points.map(p=>dot(panel.n,p)-plane), excess=Math.max(...residual)
  const ids=V.filter(v=>Math.abs(residual[v])<=tol && Math.abs(excess)<=tol)
  const margin=ids.length?Math.min(...ids.map(v=>finiteMargin(panel,points[v],width))):null
  const crossings=[]
  for(const [a,b] of wires){
    if(residual[a]*residual[b]>=0 || Math.min(Math.abs(residual[a]),Math.abs(residual[b]))<=tol)continue
    const t=residual[a]/(residual[a]-residual[b])
    const p=add(mul(points[a],1-t),mul(points[b],t))
    if(finiteMargin(panel,p,width)>=-tol)crossings.push({edge:[a,b],p})
  }
  // Each +/- cap circle has centre +/- axis/sqrt(3) and radius sqrt(2/3).
  const arcExcess=radius*Math.max(...axes.map(e=>{
    const a=Math.min(1,Math.abs(dot(panel.n,e)))
    return a/Math.sqrt(3)+Math.sqrt(2*(1-a*a)/3)
  }))-plane
  const cuts=[]
  if(contact){
    // n·x(t) = A cos(t) + B sin(t) + C on each directed quarter circle.
    const projection=axes.map(e=>dot(panel.n,e)*radius)
    for(const f of flags){
      const d=3-f.j-f.k
      const a=sign(f.v,f.j)*projection[f.j]*Math.sqrt(2/3)
      const b=sign(f.v,d)*projection[d]*Math.sqrt(2/3)
      const target=plane-sign(f.v,f.k)*projection[f.k]/Math.sqrt(3)
      const u=target/Math.hypot(a,b)
      if(Math.abs(u)>1+tol)continue
      const offset=Math.atan2(b,a)
      const alpha=Math.acos(Math.abs(Math.abs(u)-1)<2e-14?Math.sign(u):Math.min(1,Math.max(-1,u)))
      for(const t of [offset-alpha,offset+alpha]){
        // Every circle hit of a cube vertex is already marked by the wire check.
        if(Math.abs(t)>=Math.PI/4-tol)continue
        const p=arc({axes,r:radius},f,.5-2*t/Math.PI)
        const inset=finiteMargin(panel,p,width)
        if(inset>=-tol&&!cuts.some(c=>Math.hypot(...sub(c.p,p))<tol))cuts.push({flag:f.id,p,inset})
      }
    }
  }
  return {ids,margin,excess,arcExcess,crossings,cuts}
}
function geometry(F,fit,s,theta,share=0){
  const {width,radius,gain}=sizes(F.d,fit,s,theta,share)
  // The +60° axial camera brings the upper panel horizontal. Align a square to it.
  const axes=(fit==='square'?[[1,0,0],[0,1,0],[0,0,1]]:F.basis)
    .map(e=>turn(e,theta-(fit==='square'?60:0)))
  const layers=[1,s].map(k=>{
    const r=k*radius,w=k*width
    const points=P.map(v=>mul(axes.map((e,j)=>mul(e,v[j])).reduce(add),r/Math.sqrt(3)))
    const checks=F.panels.map(panel=>inspect(panel,points,w,axes,r,fit==='contact'))
    return {w,r,points,checks,axes}
  })
  return {layers,gain,innerGap:layers[1].w*F.d-(width*F.d+Math.max(...layers[0].checks.map(c=>c.excess)))}
}
// Parameter u=0..1 follows the outward traversal of one lens boundary.
function arc({axes,r},{v,j,k},u){
  const d=3-j-k, t=(.5-u)*Math.PI/2
  return mul(add(mul(axes[k],sign(v,k)/Math.sqrt(3)),
    mul(add(mul(axes[j],sign(v,j)*Math.cos(t)),mul(axes[d],sign(v,d)*Math.sin(t))),Math.sqrt(2/3))),r)
}

return {frame,V,I,wires,flags,tetra,geometry,arc,ratio,phaseFor,rad,turn,finiteMargin,mul,add,dot,cross,unit,sub}
})(),G=(()=>{
const {arc,flags,finiteMargin,turn,ratio,phaseFor,rad}=M;
// 043 x 044. Normalized to the current outer width. Points are shell-local.
const lower=2*(Math.SQRT2-1),upper=4/(1+Math.sqrt(10))
const triple=2*(3+Math.SQRT2)/9
const tripleAngle=Math.atan((1-2*(11-6*Math.SQRT2)/7)/Math.sqrt(3))/rad
const mod=(x,k=360)=>(x%k+k)%k
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const sign=(v,j)=>v&(1<<j)?-1:1
const tol=1e-12, quarter=Math.PI/4
function pose(F,s,theta){
  return {axes:F.basis.map(e=>turn(e,theta)),r:s*Math.sqrt(6)/8*ratio(theta)}
}
function panelArcs(F,L,panel){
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
function gate(F,s,theta){
  const inner=pose(F,s,theta)
  const panels=F.panels.map((_,j)=>{
    const arcs=panelArcs(F,inner,j),active=arcs.filter(a=>a.active).map(a=>a.id)
    return {panel:j,arcs,active,count:active.length,tangent:arcs.filter(a=>a.tangent).map(a=>a.id),
      roots:arcs.reduce((sum,a)=>sum+(a.active?a.cuts.length:0),0),peak:Math.max(...arcs.map(a=>a.gap))}
  })
  return {theta,s,inner,panels,wireGap:(s-1)*F.d}
}
function handoff(F,p,theta){
  const center=60*Math.min(5,Math.floor(theta/60))+30
  const pair=panelArcs(F,pose(F,.84,center),p).filter(a=>a.active)
  const earlier=panelArcs(F,pose(F,.84,center-1),p)
  return pair.sort((a,b)=>earlier[b.id].gap-earlier[a.id].gap).map(a=>a.id)
}
// Independent analytic supports, ordered as increasing, increasing and decreasing
// functions of angle from 0 to 30 degrees. Strictly positive counts one arc per circle.
function supports(s,theta){
  const t=(1-Math.sqrt(3)*Math.tan(Math.abs(mod(theta+30,60)-30)*rad))/2
  return [1+Math.SQRT2*Math.hypot(t,1-t),
    1-t+Math.SQRT2*Math.hypot(1,t),t+Math.SQRT2*Math.hypot(1,1-t)].map(b=>(s*b-2)/(4*Math.sqrt(3)))
}
function intervals(s){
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
function grid(F,s,n,offset,direction=1){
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
function spinReadout(F,s,theta,p){
  const g=gate(F,s,theta),q=g.panels[p],tie=Math.abs(mod(theta,60)-30)<1e-9
  return {theta,peak:q.peak,open:+!!q.count,count:q.count,ids:q.active,
    contact:tie?0:Math.cos(3*theta*rad)>0?1:-1,size:ratio(theta)}
}
function gateCoefficients(D){
  if(D===0||D===1)return {dc:D,m6:0,m12:0}
  return {dc:D,m6:-Math.sin(Math.PI*D)/Math.PI,m12:Math.sin(2*Math.PI*D)/(2*Math.PI)}
}

return {pose,gate,intervals,supports,mod,lower,upper}
})(),mesh={"vertices": [[0.0, 0.5773502691896257, -0.20710678118654752], [-0.14644660940672624, 0.3236973011009816, -0.5], [-0.3535533905932738, -0.03502216650616874, -0.5], [-0.5, -0.28867513459481287, -0.20710678118654752], [-0.5, -0.28867513459481287, 0.20710678118654752], [-0.3535533905932738, -0.03502216650616874, 0.5], [-0.14644660940672624, 0.3236973011009816, 0.5], [0.0, 0.5773502691896257, 0.20710678118654752], [-0.20710678118654752, -0.28867513459481287, -0.5], [0.20710678118654752, -0.28867513459481287, -0.5], [0.5, -0.28867513459481287, -0.20710678118654752], [0.5, -0.28867513459481287, 0.20710678118654752], [0.20710678118654752, -0.28867513459481287, 0.5], [-0.20710678118654752, -0.28867513459481287, 0.5], [0.3535533905932738, -0.03502216650616874, -0.5], [0.14644660940672624, 0.3236973011009816, -0.5], [0.14644660940672624, 0.3236973011009816, 0.5], [0.3535533905932738, -0.03502216650616874, 0.5]], "faces": [[0, 1, 2, 3, 4, 5, 6, 7], [3, 8, 9, 10, 11, 12, 13, 4], [10, 14, 15, 0, 7, 16, 17, 11]]},evidence={"pairs": {"own": 512, "both90": 512, "bothRandom": 512, "first90": 0, "opposed90": 0, "noise1e-9": 268, "noise1e-8": 22, "noise1e-7": 4, "noise0.000001": 0, "otherSame": 412, "otherOpposite": 0, "otherMatched": 512, "sameOpposite": 0}, "traces": {"14_all_own": [76059, 12944, 76059, 12944, 12944], "14_all_own90": [76059, 0, 76059, 12944, 12944], "14_all_vary": [76059, 4051, 76059, 12944, 12944], "14_all_oneFace90": [76059, 0, 0, 0, 0], "14_all_other": [76059, 2846, 2710, 143, 133], "14_all_other90": [76059, 3459, 2710, 143, 133], "14_all_offset47": [76059, 3719, 74, 32, 22], "14_all_inverse": [76059, 0, 76059, 12944, 12944], "14_redirect_own": [86, 81, 86, 81, 81], "14_redirect_own90": [86, 0, 86, 81, 81], "14_redirect_vary": [86, 26, 86, 81, 81], "14_redirect_oneFace90": [86, 0, 0, 0, 0], "14_redirect_other": [86, 4, 0, 0, 0], "14_redirect_other90": [86, 4, 0, 0, 0], "14_redirect_offset47": [86, 2, 0, 0, 0], "14_redirect_inverse": [86, 0, 86, 81, 81], "15_all_own": [88398, 15857, 88398, 15857, 15857], "15_all_own90": [88398, 0, 88398, 15857, 15857], "15_all_vary": [88398, 4956, 88398, 15857, 15857], "15_all_oneFace90": [88398, 0, 0, 0, 0], "15_all_other": [88398, 4807, 2386, 142, 105], "15_all_other90": [88398, 3540, 2386, 142, 105], "15_all_offset47": [88398, 3732, 3569, 474, 396], "15_all_inverse": [88398, 0, 88398, 15857, 15857], "15_redirect_own": [112, 106, 112, 106, 106], "15_redirect_own90": [112, 0, 112, 106, 106], "15_redirect_vary": [112, 31, 112, 106, 106], "15_redirect_oneFace90": [112, 0, 0, 0, 0], "15_redirect_other": [112, 17, 0, 0, 0], "15_redirect_other90": [112, 0, 0, 0, 0], "15_redirect_offset47": [112, 6, 1, 1, 1], "15_redirect_inverse": [112, 0, 112, 106, 106], "14_all_matched": [76059, 0, 76059, 9275, 9107], "14_redirect_matched": [86, 0, 86, 8, 8], "14_all_matched47": [76059, 0, 76059, 9792, 9664], "14_redirect_matched47": [86, 0, 86, 15, 15], "15_all_matched": [88398, 0, 88398, 11929, 11690], "15_redirect_matched": [112, 0, 112, 24, 24], "15_all_matched47": [88398, 0, 88398, 11917, 11666], "15_redirect_matched47": [112, 0, 112, 38, 38]}, "events": [{"t": 0, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 0, "outA": 0, "outB": 0, "outC": 0, "inA": 0, "inB": 0, "inC": 0}, {"t": 1, "side": 1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 1, "outA": 0, "outB": 0, "outC": 1, "inA": 0, "inB": 1, "inC": 0}, {"t": 2, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 2, "outA": 0, "outB": 1, "outC": 1, "inA": 1, "inB": 1, "inC": 0}, {"t": 3, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 2, "outA": 0, "outB": 1, "outC": 1, "inA": 1, "inB": 1, "inC": 0}, {"t": 4, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 2, "outA": 0, "outB": 1, "outC": 1, "inA": 1, "inB": 1, "inC": 0}, {"t": 5, "side": 1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 3, "outA": 0, "outB": 2, "outC": 1, "inA": 2, "inB": 1, "inC": 0}, {"t": 6, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 4, "outA": 0, "outB": 2, "outC": 2, "inA": 2, "inB": 2, "inC": 0}, {"t": 7, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 4, "outA": 0, "outB": 2, "outC": 2, "inA": 2, "inB": 2, "inC": 0}, {"t": 8, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 4, "outA": 0, "outB": 2, "outC": 2, "inA": 2, "inB": 2, "inC": 0}, {"t": 9, "side": 1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 5, "outA": 0, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 0}, {"t": 10, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 6, "outA": 1, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 1}, {"t": 11, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 6, "outA": 1, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 1}, {"t": 12, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 6, "outA": 1, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 1}, {"t": 13, "side": 1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 4, "inC": 1}, {"t": 14, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 4, "inC": 1}, {"t": 15, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 4, "inC": 1}, {"t": 16, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 1, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 3, "inC": 1}, {"t": 17, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 2, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 3, "inC": 1}, {"t": 18, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 4, "inC": 1}, {"t": 19, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 4, "inC": 1}, {"t": 20, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 5, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 4, "inC": 1}, {"t": 21, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 6, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 4, "inC": 1}, {"t": 22, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 2, "inB": 4, "inC": 2}, {"t": 23, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 2, "inB": 4, "inC": 2}, {"t": 24, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 9, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 2}, {"t": 25, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 10, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 26, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 27, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 28, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 13, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 29, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 14, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 30, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 31, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 32, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 17, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 2, "inB": 2, "inC": 3}, {"t": 33, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 18, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 3}, {"t": 34, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 3, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 4}, {"t": 35, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 3, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 4}, {"t": 36, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 21, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 3, "outB": 2, "outC": 2, "inA": 3, "inB": 0, "inC": 4}, {"t": 37, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 22, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 3}, {"t": 38, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 3}, {"t": 39, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 3}, {"t": 40, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 25, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 41, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 26, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 42, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 3, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 4}, {"t": 43, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 3, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 4}, {"t": 44, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 29, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 3, "outB": 2, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 45, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 30, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 46, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 3, "outB": 2, "outC": 3, "inA": 4, "inB": 1, "inC": 3}, {"t": 47, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 3, "outB": 2, "outC": 3, "inA": 4, "inB": 1, "inC": 3}, {"t": 48, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 33, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 3, "outB": 2, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 49, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 34, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 50, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 2}, {"t": 51, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 2}, {"t": 52, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 37, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 53, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 38, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 54, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 2}, {"t": 55, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 2}, {"t": 56, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 41, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 57, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 42, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 4, "inB": 2, "inC": 1}, {"t": 58, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 59, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 60, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 45, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 61, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 46, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 62, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 63, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 64, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 49, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 65, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 50, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 66, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 67, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 68, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 53, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 69, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 54, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 70, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 71, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 72, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 57, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 2}, {"t": 73, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 58, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 74, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 75, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 76, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 61, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 77, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 62, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 78, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 79, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 80, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 65, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 3, "inC": 2}, {"t": 81, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 66, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 2}, {"t": 82, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 3}, {"t": 83, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 3}, {"t": 84, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 69, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 3}, {"t": 85, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 70, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 2}, {"t": 86, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 87, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 88, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 73, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 89, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 74, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 90, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 91, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 92, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 77, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 93, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 78, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 94, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 95, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 96, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 81, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 2}, {"t": 97, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 82, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 98, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 99, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 100, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 85, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 101, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 86, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 102, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 103, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 104, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 89, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 3, "inC": 2}, {"t": 105, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 90, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 2}, {"t": 106, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 3}, {"t": 107, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 3}, {"t": 108, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 93, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 3, "inB": 1, "inC": 3}, {"t": 109, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 94, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 2, "inC": 2}, {"t": 110, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 111, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 2, "inC": 2}, {"t": 112, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 97, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 113, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 98, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 114, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 115, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 116, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 101, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 117, "side": 1, "j": 2, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 102, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 118, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 119, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 120, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 105, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 2, "outC": 3, "inA": 2, "inB": 3, "inC": 2}, {"t": 121, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 106, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 3, "inB": 3, "inC": 1}, {"t": 122, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 123, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 4, "inB": 3, "inC": 1}, {"t": 124, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 109, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 2, "inC": 1}, {"t": 125, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 110, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 126, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 127, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 3, "outC": 4, "inA": 3, "inB": 3, "inC": 2}, {"t": 128, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 113, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 2, "outC": 4, "inA": 2, "inB": 3, "inC": 2}, {"t": 129, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 114, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 130, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 131, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 132, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 1, "launchTick": 117, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 133, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 118, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 134, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 135, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 136, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 121, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 137, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 122, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 138, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 139, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 140, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 125, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 141, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 126, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 142, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 143, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 144, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 129, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 145, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 130, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 146, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 147, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 148, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 133, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 149, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 134, "inReach": 1, "verdict": "rejected", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 150, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 151, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 152, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 137, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 153, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 138, "inReach": 1, "verdict": "rejected", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 154, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 155, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 156, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 141, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 157, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 142, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 158, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 159, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 160, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 145, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 161, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 146, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 162, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 163, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 164, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 149, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 165, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 150, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 166, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 167, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 168, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 153, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 169, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 154, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 170, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 171, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 172, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 157, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 173, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 158, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 174, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 175, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 176, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 161, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 177, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 162, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 178, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 179, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 180, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 165, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 181, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 166, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 182, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 183, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 184, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 169, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 185, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 170, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 186, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 187, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 188, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 173, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 189, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 174, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 190, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 191, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 192, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 177, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 193, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 178, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 194, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 195, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 196, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 181, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 197, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 182, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 198, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 199, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 200, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 185, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 201, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 186, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 202, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 203, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 204, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 189, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 205, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 190, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 206, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 207, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 208, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 193, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 209, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 194, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 210, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 211, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 212, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 197, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 213, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 198, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 214, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 215, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 216, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 201, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 217, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 202, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 218, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 219, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 220, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 205, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 221, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 206, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 222, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 223, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 224, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 209, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 225, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 210, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 226, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 227, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 228, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 213, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": 1, "lower": 1, "flying": 7, "outA": 2, "outB": 3, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 229, "side": 1, "j": 2, "spin": 1, "arrivalSide": 1, "arrivalJ": 2, "launchTick": 214, "inReach": 1, "verdict": "received", "meeting": 1, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 4, "inB": 1, "inC": 2}, {"t": 230, "side": -1, "j": 1, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 231, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 5, "inB": 1, "inC": 2}, {"t": 232, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 0, "launchTick": 217, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 233, "side": 1, "j": 1, "spin": 1, "arrivalSide": 1, "arrivalJ": 0, "launchTick": 218, "inReach": 1, "verdict": "received", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 3, "inB": 1, "inC": 3}, {"t": 234, "side": -1, "j": 2, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 235, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": -1, "lower": 1, "flying": 8, "outA": 1, "outB": 4, "outC": 3, "inA": 3, "inB": 2, "inC": 3}, {"t": 236, "side": 0, "j": -1, "spin": 0, "arrivalSide": -1, "arrivalJ": 2, "launchTick": 221, "inReach": 0, "verdict": "blocked", "meeting": 0, "upper": -1, "lower": 1, "flying": 7, "outA": 1, "outB": 3, "outC": 3, "inA": 3, "inB": 2, "inC": 2}, {"t": 237, "side": 1, "j": 1, "spin": -1, "arrivalSide": 1, "arrivalJ": 1, "launchTick": 222, "inReach": 1, "verdict": "received", "meeting": 1, "upper": 1, "lower": 1, "flying": 7, "outA": 1, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 2}, {"t": 238, "side": -1, "j": 0, "spin": -1, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}, {"t": 239, "side": 0, "j": -1, "spin": 0, "arrivalSide": 0, "arrivalJ": -1, "launchTick": -1, "inReach": 0, "verdict": "none", "meeting": 0, "upper": 1, "lower": 1, "flying": 8, "outA": 2, "outB": 4, "outC": 2, "inA": 4, "inB": 1, "inC": 3}]};
const Flight=(()=>{const {PI,cos,sin,hypot,abs,atan2}=Math
const mod=(x,n=360)=>((x%n)+n)%n
const rad=PI/180,az=j=>90+120*j
const dist=(a,b)=>abs(mod(a-b+180)-180)
const label=(side,j)=>(side>0?'U':'L')+'ABC'[j]
// Centers of the six missing triangular faces at the welded seams.
// A wire joins each centroid radially to the matching crown of a larger torus.
const gaps=[[[7,6,16],[4,5,13],[11,12,17]],[[0,1,15],[3,2,8],[10,9,14]]]
const gapR=1/Math.sqrt(6)
const gapH=(1+Math.SQRT1_2-.5)/3
const R=2*gapR,r=gapH
function path(o,u){
 // The first and last tenth of the transit are radial bridges.
 const q=Math.max(0,Math.min(1,(u-.1)/.8)),a=(az(o.j)+120*o.spin*q)*rad
 const rho=Math.min(1,Math.max(0,Math.min(u,1-u)*10))*(R-gapR)+gapR+r*sin(PI*q)
 return [rho*cos(a),rho*sin(a),o.side*r*cos(PI*q)]
}

return {path,gaps,az,R,r}})();
const $=id=>document.getElementById(id),F=M.frame(mesh),{add,mul,dot,sub,unit,cross,rad}=M
const {cos,sin,PI,sqrt,abs,min,max,hypot}=Math,τ=PI*2,deg=x=>x*rad,clip=(x,a,b)=>max(a,min(b,x)),round=(x,n=3)=>Math.abs(x)<.5*10**-n?(0).toFixed(n):x.toFixed(n)
const green='#65e7cd',blue='#83b2fa',amber='#ffc381',white='#e9f2ff',pink='#ff86ab',muted='#a4bdcf'
let angle=30,view='orbit',az=134,el=20,zoom=1,running=false,tab=0,last=0,drag=null,schedule
const sign=(v,i)=>v&(1<<i)?-1:1
const faces=M.wires.map(([a,b],idx)=>{
  const fixed=M.I.filter(i=>!((a^b)&1<<i)),flags=M.flags.filter(f=>(f.v===a&&f.end===b)||(f.v===b&&f.end===a))
  return {idx,a,b,fixed,flags}
})
const width=()=>clip(+$('width').value||100,.001,100000),scale=()=>+$('scale').value
function ctx(id){
 const c=$(id),w=c.clientWidth,h=c.clientHeight,p=min(2,devicePixelRatio||1)
 if(c.width!==Math.round(w*p)||c.height!==Math.round(h*p)){c.width=Math.round(w*p);c.height=Math.round(h*p)}
 const b=c.getContext('2d');b.setTransform(p,0,0,p,0,0);b.clearRect(0,0,w,h)
 return {b,w,h}
}
function path(b,pts,color,lw=1,fill=null,dash=[]){
 if(!pts.length)return
 b.beginPath();pts.forEach(([x,y],j)=>j?b.lineTo(x,y):b.moveTo(x,y))
 if(fill){b.fillStyle=fill;b.fill()}
 if(color){b.strokeStyle=color;b.lineWidth=lw;b.setLineDash(dash);b.stroke();b.setLineDash([])}
}
function ring(b,[x,y],r,c,fill,lw=1){b.beginPath();b.arc(x,y,r,0,τ);if(fill){b.fillStyle=fill;b.fill()}if(c){b.strokeStyle=c;b.lineWidth=lw;b.stroke()}}
function text(b,x,y,s,col=muted,size=12,align='left'){
 b.fillStyle=col;b.textAlign=align;b.font='500 '+size+'px "Segoe UI",sans-serif';b.fillText(s,x,y)
}
const run=(n,fn)=>Array.from({length:n+1},(_,k)=>fn(k/n))
const tip=(L,a,j)=>mul(L.axes[j],sign(a,j)*L.r*2/sqrt(3))
function poly(L,f){return [L.points[f.a],tip(L,f.a,f.fixed[0]),L.points[f.b],tip(L,f.a,f.fixed[1])]}
const middle=pts=>mul(pts.reduce(add),1/pts.length)
function at(t){
 const s=scale(),mode=$('fit').value,fit=sqrt(6)/8*M.ratio(t)
 const R=mode==='nested'?s*F.d:mode==='fixed'?sqrt(6)/8:fit
 const ratio=R/fit
 return {s,R,ratio,effective:s*ratio}
}
function detect(t){
 const p=at(t),a=Math.abs(G.mod(t+30,60)-30),h=G.supports(p.effective,t),rim=max(...h)
 const patch=a>=15?p.s*p.R-F.d:rim
 return {...p,rim,patch,count:h.filter(x=>x>1e-12).length}
}
function reading(t){
 const D=detect(t),id=+$('panel').value,p=F.panels[id],g=G.gate(F,D.effective,t),q=g.panels[id]
 const L={...g.inner,r:D.R}
 L.points=M.V.map(v=>mul(L.axes.map((e,i)=>mul(e,sign(v,i))).reduce(add),L.r/sqrt(3)))
 const leading=faces.map(f=>({f,value:dot(middle(poly(L,f)),p.n)})).sort((a,b)=>b.value-a.value)[0].f
 const h=[-p.n[1],p.n[0],0],plane=mul(p.n,p.dist),rc=sqrt(max(0,g.inner.r**2-F.d**2))
 const cuts=q.arcs.flatMap(a=>a.cuts.map(c=>c.point))
 const get=a=>add(plane,add(mul(h,rc*cos(a)),[0,0,rc*sin(a)]))
 const angles=[0,...cuts.map(v=>G.mod(Math.atan2(v[2],dot(v,h)),τ)),τ].sort((a,b)=>a-b)
 const pieces=[]
 if(D.patch>1e-12)for(let i=1;i<angles.length;i++){
    const lo=angles[i-1],hi=angles[i],mid=get((lo+hi)/2)
    if(hi-lo<1e-10)continue
    if(L.axes.filter(e=>abs(dot(mid,e))>=g.inner.r/sqrt(3)-1e-11).length>=2)pieces.push(run(64,x=>get(lo+(hi-lo)*x)))
 }
 return {...D,p,q,id,L,g,leading,h,cuts,pieces,plane,rc}
}
function project(w,h,look,raise,factor,center=[0,0,0]){
 const a=deg(look),e=deg(raise),right=[-sin(a),cos(a),0],toward=[cos(e)*cos(a),cos(e)*sin(a),sin(e)],up=cross(toward,right)
 return v=>{const d=sub(v,center);return [w/2+factor*dot(d,right),h/2-factor*dot(d,up),dot(d,toward)]}
}
function draw(D){
 const {b,w,h}=ctx('space'),one=view==='face',top=view==='top',L=D.L,fid=D.leading.idx
 const to=project(w,h,top?90:one?150+D.id*120:az,top?90:one?0:el,min(w/(one?1.18:1.48),h/(one?1.16:1.52))*zoom,one?D.plane:[0,0,0])
 b.lineCap='round';b.lineJoin='round'
 const line=(pts,...a)=>path(b,pts.map(to),...a)
 const shown=faces.filter(f=>!one||f.idx===fid)
 const active=abs(D.ratio-1)<1e-10
 if($('shell').checked){
    for(const [j,p] of F.panels.entries()){
       if(one&&j!==D.id)continue
       line([...p.pts,p.pts[0]],j===D.id?'#83b2facf':'#6998cf87',1.4,j===D.id?'#558fc810':'#497da00a')
       for(const v of p.pts)ring(b,to(v),2.1,null,'#9fcaff')
       if(one)line([p.pts[0],p.pts[4]],'#6580a345',1,null,[3,5])
    }
 }
 const aligned=f=>active&&F.panels.some(p=>poly(L,f).every(v=>abs(dot(v,p.n)-p.dist)<1e-9))
 const rhombs=shown.map(f=>({f,pts:poly(L,f),front:to(middle(poly(L,f)))[2]})).sort((a,b)=>a.front-b.front)
 if($('rhomb').checked)for(const {f,pts,front} of rhombs){
    const focus=aligned(f),color=focus?amber:front<0&&!one?'#5acfbb65':green
    line([...pts,pts[0]],color,focus?2.3:1.35,focus?'#ffc38118':'#58ceb909')
    for(const v of [pts[1],pts[3]])ring(b,to(v),2.9,'#0b182a',color)
 }
 if($('cube').checked)for(const f of shown)line([L.points[f.a],L.points[f.b]],'#e2eaffbf',1.25,null,[5,5])
 if($('tetra').checked&&!one)for(const [a,c] of M.tetra)line([L.points[a],L.points[c]],(a===0||[3,5,6].includes(a))?'#c0a3ffc9':'#8794efbe',1.15)
 if($('lens').checked)for(const {f,front} of rhombs){
    const pts=f.flags.flatMap(a=>run(36,u=>M.arc(L,a,u)))
    line(pts,front<0&&!one?'#ecad6563':'#ffc581d9',1.2,front<0&&!one?'#ffbf760a':'#ffbb6621')
 }
 if($('inside').checked){
    for(const f of shown)for(const a of f.flags){
       const hot=D.q.arcs[a.id].active
       line(run(36,u=>M.arc(D.g.inner,a,u)),hot?pink:one?'#ffa7c7c2':'#f1a1b658',hot?2:1.1)
    }
    if(!one&&$('rhomb').checked)for(const v of poly(L,D.leading).map(x=>mul(x,D.s)))ring(b,to(v),2,null,'#e3a4ba')
    for(const piece of D.pieces)line(piece,'#fff3ad',2.5)
    for(const v of D.cuts)ring(b,to(v),4,'#162633',pink)
 }
 if($('cube').checked||$('rhomb').checked)for(const j of (one?[D.leading.a,D.leading.b]:M.V)){
    const pt=to(L.points[j]);ring(b,pt,3.1,'#0c1a27',white)
    if(one)text(b,pt[0]+8,pt[1]-8,j,white,14)
 }
 if(!one&&$('rhomb').checked&&active){
    for(const p of F.panels){
       const hits=[...L.points,...M.I.flatMap(j=>[tip(L,0,j),tip(L,7,j)])].filter(x=>abs(dot(x,p.n)-p.dist)<1e-9)
       if(hits.length===2)line(hits,amber,2.7)
    }
 }
 text(b,16,h-16,top?'0–7 axis':one?'Panel '+'ABC'[D.id]+'  /  Edge '+D.leading.a+'–'+D.leading.b:'Drag to orbit   ·   Scroll to zoom')
 text(b,w-16,h-16,(100*zoom).toFixed(0)+'%',muted,12,'right')
}
function cut(D){
 const {w,h,b}=ctx('section'),base=[w/2,h/2],z=min(w,h)*.43/max(D.rc,.095)
 const proj=v=>[w/2+dot(v,D.h)*z,h/2-v[2]*z]

 path(b,[[0,h/2],[w,h/2]],'#223b51');path(b,[[w/2,0],[w/2,h]],'#223b51')
 if(D.rc>0){
   b.setLineDash([3,4]);ring(b,base,z*D.rc,'#50697e',null);b.setLineDash([])
   for(const a of D.pieces)path(b,a.map(proj),amber,3)
   for(const c of D.cuts)ring(b,proj(c),4.5,'#152536',pink)
 }else if(abs(D.patch)<1e-10)ring(b,base,4,null,amber)
 if(D.patch< -1e-10)text(b,w/2,h/2-7,'No intersection',muted,13,'center')
 text(b,0,14,'Panel slice',muted,12)
 const length=10**Math.floor(Math.log10(56*width()/z)),px=z*length/width()
 path(b,[[w-px-4,h-13],[w-4,h-13]],'#b4c9dc',2)
 text(b,w-4,h-20,String(Number(length.toPrecision(1)))+' mm',muted,11,'right')
}
function measure(D){
 const W=width(),mm=x=>round(x*W,W<10?6:3)+' mm',a=D.R/sqrt(3)
 const flush=abs(D.ratio-1)<1e-9,flat=abs(G.mod(angle,60)-30)<1e-8
 $('contact').textContent=flush?flat?'3 faces flush':'3 edges touching':'Clear'
 $('theta').textContent=round(angle,2)+'°';$('dial').value=angle
 $('scaleText').textContent=round(D.s,4);$('panelTitle').textContent='Panel '+'ABC'[D.id]+' · '+D.leading.a+'–'+D.leading.b
 $('readout').textContent=D.q.count+(D.q.count===1?' rim · ':' rims · ')+D.q.roots+' hits'
 $('summary').textContent=D.q.count?'Open · '+D.q.active.map(i=>'flag '+i).join(' + '):D.q.tangent.length?'Rim tangency · no positive opening':D.patch>1e-12?'Rim closed · filled lens intersects':abs(D.patch)<1e-10?'Filled lens just touches':'Both measurements clear'
 $('rimGap').textContent=mm(D.rim);$('patchGap').textContent=mm(D.patch);$('flatGap').textContent=mm(F.d*(1-D.effective))
 $('edge').textContent=mm(2*a);$('tips').textContent=mm(4*a);$('area').textContent=round(2*sqrt(2)*a*a*W*W,W<10?6:2)+' mm²';$('clear').textContent=mm(F.d*(1-D.ratio))
 for(const b of document.querySelectorAll('[data-angle]'))b.classList.toggle('active',abs(+b.dataset.angle-angle)<.0001)
 for(const b of document.querySelectorAll('[data-size]'))b.classList.toggle('active',abs(+b.dataset.size-D.s)<1e-6)
}
function stats(){
 const m=$('fit').value,s=scale()
 function entry(key){
   if(detect(0)[key]>=-1e-12)return 0
   if(detect(30)[key]<=1e-12)return 30
   let l=0,r=30
   for(let i=0;i<48;i++){const x=(l+r)/2;if(detect(x)[key]>0)r=x;else l=x}
   return (l+r)/2
 }
 const rim=m==='contact'?30*(1-G.intervals(s).coverage):30
 const patch=m==='contact'?entry('patch'):30
 schedule={rim,patch}
 $('band').textContent='Rim '+round((30-rim)/.3,2)+'%  ·  Filled '+round((30-patch)/.3,2)+'%'
 $('window').textContent=rim>=30?'No positive rim window':rim<1e-9?'Rim open through the turn':'Rim '+round(rim,3)+'° – '+round(60-rim,3)+'°  ·  repeats every 60°'
}
function chart(){
 const {b,w,h}=ctx('timeline'),x=t=>52+(w-68)*t/360
 for(const [i,k] of ['rim','patch'].entries()){
    const y=14+i*23,c=i?amber:pink
    text(b,0,y+4,i?'Filled':'Rim',c,12)
    b.fillStyle='#233548';b.fillRect(x(0),y-6,x(360)-x(0),12)
    const l=schedule[k]
    for(let j=0;j<6;j++)if(l<30){
      b.fillStyle=c;b.fillRect(x(60*j+l),y-6,max(1,x(60-l)-x(l)),12)
    }
 }
 for(let k=0;k<=360;k+=60)text(b,x(k),64,k+'°',muted,11,'center')
 path(b,[[x(angle),1],[x(angle),47]],white,1.6)
}
function update(){
 if(tab===2)return phase()
 if(tab===1)return track()
 const d=reading(angle);draw(d);cut(d);measure(d);chart()
}
function save(blob,name){
 const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name;a.click()
 setTimeout(()=>URL.revokeObjectURL(a.href),1500)
}
function scan(){
 const W=width(),lines=['turn_deg,fit,panel_width_mm,s,cube_edge_mm,flat_inner_clearance_mm,rim_reach_mm,filled_reach_mm,rims_per_panel,rim_crossings_per_panel,filled_open']
 for(let i=0;i<3600;i++){
  const d=detect(i/10)
  lines.push([i/10,$('fit').value,W,d.s,2*d.R*W/sqrt(3),W*(1-d.effective)*F.d,W*d.rim,W*d.patch,d.count,d.count*2,+(d.patch>1e-12)].join(','))
 }
 save(new Blob([lines.join('\n')+'\n'],{type:'text/csv'}),'Rhombic-'+$('fit').value+'-'+scale()+'.csv')
}
function phase(){
 const {b,w,h}=ctx('angles'),q=+$('axis').value,mode=$('mode').value,a=q+25,c=(mode==='both'?q:mode==='one'?0:-q)-25
 for(const [i,theta] of [a,c].entries()){
    const x=w*(.26+.48*i),y=h*.45,r=min(w*.20,h*.34),col=i?amber:green
    ring(b,[x,y],r,'#456377','#091421');text(b,x,h-9,(i?'Face B   ':'Face A   ')+theta+'°',col,13,'center')
    for(let j=0;j<12;j++)path(b,[1,.90].map(s=>[x+r*s*sin(j*PI/6),y-r*s*cos(j*PI/6)]),'#4f6d81')
    const pt=t=>[x+r*.83*cos(t*rad),y-r*.83*sin(t*rad)]
    path(b,[[x,y],pt(i?-25:25)],'#7f97aa',1.5,null,[3,4]);path(b,[[x,y],pt(theta)],col,3)
    ring(b,pt(theta),5,null,col);ring(b,[x,y],3,null,white)
 }
 $('phaseAngle').textContent=q+'°'
 $('phaseOut').textContent='D = '+(G.mod(a-c+180)-180)+'°    ·    change '+(G.mod(a-c-50+180)-180)+'°'
 $('pairRows').innerHTML=Object.entries({own:'Original',both90:'Both +90°',first90:'First only +90°',opposed90:'Opposite turns',otherSame:'Other clock, same sign',otherMatched:'Other clock, matched counters'}).map(([k,v])=>'<tr><td>'+v+'</td><td>'+evidence.pairs[k]+' / 512</td></tr>').join('')
 $('returnsTable').innerHTML=Object.entries({own:'Original',own90:'Both +90°',vary:'Varying common turn',oneFace90:'First only +90°',other:'Neighbour',matched:'Neighbour aligned once',offset47:'Offset 47',matched47:'Offset 47 aligned once'}).map(([k,v])=>{
    const scores=evidence.traces[$('cohort').value+'_'+$('scope').value+'_'+k]
    return '<tr><td>'+v+'</td>'+scores.map((x,i)=>'<td>'+(k.startsWith('matched')&&i===1?'—':x.toLocaleString('en-US'))+'</td>').join('')+'</tr>'
 }).join('')
}
let tick=157,fa=125,fe=34,follow=false,live=false
const trace=evidence.events,routeName=(s,j)=>s?(s>0?'Upper ':'Lower ')+'ABC'[j]:'—'
const center=(j,s)=>middle(Flight.gaps[+(s>0)][j].map(i=>mesh.vertices[i]))
const polar=(a,r,z=0)=>[cos(a*rad)*r,sin(a*rad)*r,z]
function hands(b,x,y,r,j,t){
    const letter='ABC'[j]
    ring(b,[x,y],r+3,'#2d526c','#0c1826f0')
    for(let m=0;m<15;m++){
       const a=τ*m/15
       path(b,[.82,.92].map(z=>[x+r*z*sin(a),y-r*z*cos(a)]),'#486278')
    }
    for(const [k,col] of [[0,amber],[1,green]]){
       const R=r*(k?.67:1)
       ring(b,[x,y],R,col+'9a',null)
       for(let i=max(0,t-14);i<=t;i++){
          const f=trace[i];if(!f.side||(k?G.mod(f.j+f.spin,3):f.j)!==j)continue
          const a=τ*(tick-i+(k?+$('slip').value:0))/15,pt=[x+R*sin(a),y-R*cos(a)]
          path(b,[[x+R*.48*sin(a),y-R*.48*cos(a)],pt],col,1.5)
          ring(b,pt,r>30?3:2,follow&&i===142?white:null,col)
       }
    }
    ring(b,[x,y],r*.36,null,'#0e1926')
    text(b,x,y+4,letter,white,r>30?13:11,'center')
}
function register(t){
 const prior=Array.from({length:min(t+1,+$('history').value)},(_,u)=>Array.from({length:15},(_,a)=>trace[t-u-15+a]))
 const marks=prior[0]
 const val=+$('slip').value
 const fits=Array.from({length:15},(_,s)=>prior.every(marks=>marks.every((v,i)=>{
   const f=marks[(i+s)%15]
   if(!v?.side)return !f?.side
   return f?.side&&v.j!==G.mod(f.j+f.spin,3)
 })))
 const n=fits.filter(Boolean).length
 $('possible').textContent=n+' / 15';$('slipN').textContent=val+(val===1?' tick':' ticks')
 $('diagnosis').textContent=(!fits[val]?'Conflict detected.':n===1?'Only this offset fits.':val?'This wrong offset also fits.':'Aligned, with alternatives.')+' '+(marks[0]?.side?'Flight #'+(t-15)+' is due now.':'No flight due.')
}
function track(){
 const {b,w,h}=ctx('flow'),to=project(w,h,fa,fe,min(w,h)*.36),t=Math.floor(tick),ev=trace[t]
 register(t)
 const line=(pts,...args)=>path(b,pts.map(to),...args)
 for(let k=0;k<12;k++){
    const a=30*k
    line(run(48,u=>polar(a,Flight.R+Flight.r*cos(τ*u),Flight.r*sin(τ*u))),'#243b51')
 }
 for(let k=0;k<8;k++)line(run(100,u=>polar(360*u,Flight.R+Flight.r*cos(τ*k/8),Flight.r*sin(τ*k/8))),'#24374b')
 for(const p of F.panels)for(const s of [1,.84])line([...p.pts,p.pts[0]].map(q=>mul(q,s)),s===1?'#739dde8f':'#5accac60',1)
 const L=M.geometry(F,'contact',.84,(30+30*tick)%360).layers[0]
 if($('showHull').checked)for(const f of faces){
   const pts=poly(L,f);line([...pts,pts[0]],'#65e7cd70',1)
 }
 for(let j=0;j<3;j++){
    const a=Flight.az(j),pin=polar(a,1/sqrt(3)),inside=mul(pin,.84),panel=F.panels[j]
    const hits=[...L.points,...M.I.flatMap(k=>[tip(L,0,k),tip(L,7,k)])].filter(x=>abs(dot(panel.n,x)-panel.dist)<1e-9)
    if(hits.length&&$('showHull').checked)line([middle(hits),pin],'#ffc381aa',1.6)
    for(const s of [-1,1]){
      const g=center(j,s)
      line([pin,g,inside],'#8fb3cf80',1.3,null,[3,3]);ring(b,to(g),2.8,null,blue)
    }
    ring(b,to(inside),4,'#10202e',green);ring(b,to(pin),4,'#10202e',amber)
    const [xx,yy]=to(polar(a,1.34))
    const r=min(25,w/21),x=clip(xx,r+5,w-r-5),y=clip(yy,r+6,h-r-6)
    path(b,[to(pin),[x,y]],'#b1cee097',1,null,[3,4])
    hands(b,x,y,r,j,t)
 }
 for(let i=max(0,t-14);i<=t;i++){
    const f=trace[i];if(!f.side)continue
    const age=(tick-i)/15,pt=Flight.path(f,age),highlight=follow?i===142:i===t||i===t-14
    const c=follow&&i===142?white:age>.72?green:age<.28?amber:blue
    line(run(36,u=>Flight.path(f,u)),highlight?'#bbcede90':'#6688ab43',1.2)
    line(run(16,u=>Flight.path(f,age*u)),highlight?c:c+'94',highlight?2.5:1.4)
    ring(b,to(pt),highlight?6:4,'#0b121c',c)
    if(highlight){const [x,y]=to(pt);text(b,x+9,y-6,'#'+i,c,13)}
 }
 if(ev.arrivalSide){
   const pt=center(ev.arrivalJ,ev.arrivalSide),v=to(pt)
   if(ev.inReach)line([pt,mul(polar(Flight.az(ev.arrivalJ),1/sqrt(3)),.84)],green,3)
   ring(b,v,9,ev.inReach?green:pink,'#0d1929',2)
   text(b,v[0]+12,v[1]+15,'#'+ev.launchTick,ev.inReach?green:pink,13)
 }
 text(b,13,h-14,'Drag to orbit  ·  15 ticks in flight')
 $('time').value=tick;$('tick').textContent='Tick '+t;$('depart').textContent=routeName(ev.side,ev.j)
 $('due').textContent=routeName(ev.arrivalSide,ev.arrivalJ)+(ev.arrivalSide?'  #'+ev.launchTick:'')
 $('verdict').textContent=ev.verdict;$('verdict').className=ev.verdict==='received'?'green':ev.verdict==='none'?'':'rose'
 $('flying').textContent=ev.flying;$('flip').textContent=ev.meeting?'Reversed':'Held'
 $('story').textContent='At 142, a packet leaves lower A. At 157, it reaches upper C and passes. Upper C also launches another packet on that tick. The pole flips before this new launch.'
 const s=ctx('pins')
 for(let j=0;j<3;j++){
   const x=s.w*(j+.5)/3,y=49,r=min(s.w/7.5,39)
   hands(s.b,x,y,r,j,t)
   text(s.b,x-12,y+r+28,ev['out'+'ABC'[j]],amber,14,'center')
   text(s.b,x+12,y+r+28,ev['in'+'ABC'[j]],green,14,'center')
 }
}
function stop(){
 running=false;live=false
 $('go').textContent='▶ Play';$('play').textContent='▶ Play'
}
function animate(now){
 const dt=min(.06,(now-last)/1000);last=now
 if(running){angle=G.mod(angle+dt*+$('speed').value);update()}
 if(live){
   tick+=dt*+$('rate').value
   if(tick>239||follow&&tick>=157){tick=follow?157:239;stop()}
   track()
 }
 if(running||live)requestAnimationFrame(animate)
}
function start(flight){
 if(running||live){stop();return}
 if(flight){live=true;if(tick>=239)tick=0;$('go').textContent='Ⅱ Pause'}
 else{running=true;$('play').textContent='Ⅱ Pause'}
 last=performance.now();requestAnimationFrame(animate)
}
function pose(v){
 view=v;zoom=1;az=134;el=20
 for(const b of document.querySelectorAll('[data-view]'))b.setAttribute('aria-pressed',String(v===b.dataset.view))
}
function jump(t){stop();follow=false;tick=clip(t,0,239);track()}
function show(n){
 stop();tab=n
 ;['geo','track','phase'].forEach((k,i)=>{$(k).hidden=i!==n;$(['showGeo','showTrack','showPair'][i]).setAttribute('aria-pressed',String(i===n))})
 update()
}
$('showGeo').onclick=()=>show(0);$('showTrack').onclick=()=>show(1);$('showPair').onclick=()=>show(2)
$('go').onclick=()=>{follow=false;start(true)}
$('play').onclick=()=>start(false)
$('focus').onclick=()=>{jump(142);follow=true;start(true)}
$('time').oninput=()=>jump(+$('time').value)
$('next').onclick=()=>jump(Math.floor(tick)+1);$('back').onclick=()=>jump(Math.ceil(tick)-1)
function flightPose(top){fa=top?90:125;fe=top?90:34;$('flyTop').setAttribute('aria-pressed',String(top));$('fly3').setAttribute('aria-pressed',String(!top));track()}
$('flyTop').onclick=()=>flightPose(true);$('fly3').onclick=()=>flightPose(false)
function clicks(key,fn){for(const b of document.querySelectorAll('[data-'+key+']'))b.onclick=()=>fn(b.dataset[key])}
clicks('view',v=>{pose(v);update()});clicks('angle',t=>{stop();angle=+t;update()})
clicks('size',v=>{$('scale').value=v;stats();update()});clicks('time',v=>jump(+v))
clicks('q',v=>{$('axis').value=v;phase()})
for(const k of ['scale','fit','width'])$(k).oninput=()=>{stats();update()}
$('width').onchange=()=>{$('width').value=width();update()}
for(const k of ['panel','shell','rhomb','cube','lens','inside','tetra','mode','axis','cohort','scope','showHull','slip','history'])$(k).oninput=update
$('dial').oninput=()=>{stop();angle=+$('dial').value;update()}
$('reset').onclick=()=>{pose('orbit');update()}
$('defaults').onclick=()=>{stop();angle=30;$('fit').value='contact';$('width').value=100;$('scale').value=.84;stats();update()}
$('csv').onclick=scan;$('save').onclick=()=>$('space').toBlob(blob=>save(blob,'Rhombi-'+round(angle,2)+'.png'))
function magnify(x){zoom=clip(zoom*x,.55,3.8);update()}
$('minus').onclick=()=>magnify(.85);$('plus').onclick=()=>magnify(1/.85)
$('space').onwheel=e=>{e.preventDefault();magnify(Math.exp(-e.deltaY*.0012))}
for(const k of ['space','flow','timeline']){
 const c=$(k)
 function seek(e){const r=c.getBoundingClientRect();stop();angle=clip(360*(e.clientX-r.left-52)/(r.width-68),0,360);update()}
 c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY];if(k==='timeline')seek(e)}
 c.onpointermove=e=>{
   if(!drag||!c.hasPointerCapture(e.pointerId))return
   if(k==='timeline')return seek(e)
   const x=(drag[0]-e.clientX)*.45,y=(e.clientY-drag[1])*.45;drag=[e.clientX,e.clientY]
   if(k==='flow'){fa+=x;fe=clip(fe+y,-89,89);$('flyTop').setAttribute('aria-pressed','false');$('fly3').setAttribute('aria-pressed','true')}
   else{
      if(view!=='orbit'){
        const a=view==='top'?90:150+120*(+$('panel').value),tilt=view==='top'?89:0,z=zoom;pose('orbit');az=a;el=tilt;zoom=z
      }
      az+=x;el=clip(el+y,-89,89)
   }
   update()
 }
 c.onlostpointercapture=()=>{drag=null}
}
window.addEventListener('resize',update)
const launchScale=Number(new URLSearchParams(location.search).get('scale'))
if(launchScale>=.5&&launchScale<=.99)$('scale').value=launchScale
stats();show(location.hash==='#pins'?1:location.hash==='#phase'?2:0)

})();