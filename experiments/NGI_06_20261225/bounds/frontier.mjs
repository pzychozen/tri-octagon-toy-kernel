// Offline evaluator. No online policy can see these targets or the held-out rays.
// Run with Node >=24. The only inputs are NGI 05 design.json and episodes.csv.
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

const read = f => readFileSync(new URL('../../NGI_05_20261225/continuous/results/'+f,import.meta.url),'utf8')
const out = (f,s) => writeFileSync(new URL('./'+f,import.meta.url),s)
const digest = s => createHash('sha256').update(s).digest('hex')
const design=read('design.json'), csv=read('episodes.csv')
const {bank}=JSON.parse(design)
const [cols,...data]=csv.trim().split(/\r?\n/).map(x=>x.split(','))
const episodes=data.filter(x=>x[0]==='arc').map(x=>Object.fromEntries(cols.map((k,i)=>[k,+x[i]])))
const {abs,sqrt,hypot,sin,cos,atan2,PI,min,max}=Math, deg=PI/180
const dot=([x,y],[a,b])=>x*a+y*b
const det=([x,y],[a,b])=>x*b-y*a
const dir=a=>[cos(a),sin(a)]
const phase=([x,y])=>atan2(y,x)
const times=(v,k)=>v.map(t=>t*k)
const mid=(lo,hi)=>lo===0?hi/2:hi===Infinity?lo*2:sqrt(lo*hi)
const choose=({lo,hi})=>lo<1&&1<hi?1:mid(lo,hi)
const caps=[3,9,Infinity]
const guards={plain:[],later5:[2,3],kept5:null,all5:[0,1,2,3]}
const eps=1e-10
const stats={maxHalfResidual:0,maxMinGainResidual:0,maxPrimaryResidual:0,maxAspectRelative:0,minWitnessSign:1,
             minBranchSine:1,minCapDistance:Infinity,minDecisionGap:1,minEndpointFromOne:Infinity,maxCollapsedSine:0}
const near=(a,b,tol=eps)=>assert(abs(a-b)<tol,JSON.stringify({a,b,tol}))

// A second feasibility test, independent of magnitudes and of the matrix parametrization.
function arc(rays) {
  const v=rays.map(phase).sort((x,y)=>x-y)
  const gaps=v.map((x,i)=>(v[i+1]??v[0]+2*PI)-x)
  const g=max(...gaps),h=(g-PI)/2
  return {half:h,center:v[gaps.indexOf(g)]+g/2+PI}
}
function conditions(axes,signs,guarded) {
  return axes.flatMap((v,k)=>{
    const a=phase(times(v,signs[k]))
    return guarded.includes(k)?[dir(a-5*deg),dir(a+5*deg)]:[times(v,signs[k])]
  })
}
// For fixed target cosines a,b and length ratio r, the sign is sign(x r a+y b).
function feasible(rays,X,Y,a,b) {
  let lo=0,hi=Infinity
  for(const w of rays) {
    const A=a*det(w,Y)/det(X,Y), B=b*det(X,w)/det(X,Y)
    if(A>0)lo=max(lo,-B/A)
    else if(A<0)hi=min(hi,-B/A)
    else if(B<=0)return null
  }
  return lo<hi?{lo,hi}:null
}
const s0=sqrt(3)/2,c=-.5
// For the 120-degree pair, one branch is exactly 60 degrees after the flip.
// The other is the second root of d²−2ab d+(a²+b²−1)=0.
function branches(a,b,theta,alpha) {
  const t=2*theta-alpha
  const other=-cos(t)
  near(other,2*a*b-.5)
  // For bisected primary axes the second candidate is a collapsed image.
  // Use sin(t) to detect it independently of cancellation at cos(t)=±1.
  if(abs(sin(t))<eps)stats.maxCollapsedSine=max(stats.maxCollapsedSine,abs(sin(t)))
  const roots=abs(sin(t))<eps?[.5]:[.5,other]
  for(const d of roots) {
    near(d*d-2*a*b*d+a*a+b*b-1,0)
    stats.minBranchSine=min(stats.minBranchSine,sqrt(1-d*d))
  }
  assert(roots.every(d=>abs(d)<1))
  return roots
}
const stretch=d=>sqrt(3*(1+d)/(1-d))
function aspect(r,d) {
  if(d===.5&&r===1)return 3
  const K=(r+1/r-2*c*d)/(s0*sqrt(1-d*d))
  assert(K>=2-eps)
  return .5*(K+sqrt(max(0,K*K-4)))
}
function capped({lo,hi},d,B) {
  if(B===Infinity)return {lo,hi,witness:choose({lo,hi})}
  // Exact boundary at 3 on the supplementary branch. Do not let floating point
  // manufacture an interval near the singleton r=1.
  const z=B===3&&d===.5?2:(B+1/B)*s0*sqrt(1-d*d)+2*c*d
  if(z<2)return null
  const rmax=.5*(z+sqrt(z*z-4))
  if(z===2)return lo<1&&1<hi?{lo:1,hi:1,witness:1}:null
  const l=max(lo,1/rmax),h=min(hi,rmax)
  if(l>=h)return null
  return {lo:l,hi:h,witness:choose({lo:l,hi:h})}
}
// Reconstruct the determinant-one map directly, independently of the aspect formula.
// The transformed X points along +x. The sign of det(X,Y) determines Y's side.
function verify(r,d,axes,a,b,rays,B) {
  const [X,Y]=axes, s=det(X,Y), t=Math.sign(s)*sqrt(1-d*d)
  const k=sqrt(s/(r*t)), C=[a,(b-d*a)/t]
  near(hypot(...C),1)
  const apply=w=>{const x=det(w,Y)/s,y=det(X,w)/s; return [k*(r*x+d*y),k*t*y]}
  const gx=w=>{const v=apply(w);return dot(v,C)/hypot(...v)}
  const e=max(abs(gx(X)-a),abs(gx(Y)-b))
  stats.maxPrimaryResidual=max(stats.maxPrimaryResidual,e)
  assert(e<eps)
  const u=apply([1,0]),v=apply([0,1])
  near(det(u,v),1,1e-8)
  const i=dot(u,u),j=dot(v,v),l=dot(u,v)
  const sv=(i+j+hypot(i-j,2*l))/(2*det(u,v))
  const rel=abs(sv/aspect(r,d)-1)
  stats.maxAspectRelative=max(stats.maxAspectRelative,rel)
  assert(rel<1e-8&&sv<=B+eps)
  const worst=min(...rays.map(gx))
  assert(worst>0)
  stats.minWitnessSign=min(stats.minWitnessSign,worst)
  return axes.map(gx)
}
const rows=[],counts=[]
for(const [name,g] of Object.entries(guards)) {
  const tally={guard:name,requests:0,feasible:0,attained:0,onlyInfimum:0,alternateStrictlyBetter:0,
               supplementary:[0,0,0],either:[0,0,0],restrictedQ:[0,0,0],collapsedAlternate:0,replay:[0,0,0]}
  const infs=[],opts=[],picks=[]
  for(const e of episodes) {
    const {group,code}=e,axes=bank[group].axes,[X,Y]=axes
    near(dot(X,Y),c); near(abs(det(X,Y)),s0)
    const labels=axes.map((_,k)=>1-2*(code>>k&1))
    const original=arc(conditions(axes,labels,[]))
    assert.equal(+(original.half>0),e.feasible)
    if(!e.feasible)continue
    assert.equal(e.complete,1)
    const h=abs(original.half/deg-e.half_deg)
    stats.maxHalfResidual=max(stats.maxHalfResidual,h)
    near(original.half/deg,e.half_deg)
    const old=axes.map(w=>dot(dir(original.center),w))
    const mg=min(...old.map(abs))
    stats.maxMinGainResidual=max(stats.maxMinGainResidual,abs(mg-e.min_all_abs))
    near(mg,e.min_all_abs)
    for(const j of [0,1]) {
      const guarded=g??[1-j,2,3]
      const goal=labels.map((v,i)=>i===j?-v:v)
      const [a,b]=old.map((v,i)=>i===j?-v:v)
      const rays=conditions(axes,goal,guarded)
      const test=arc(rays)
      const I=feasible(rays,X,Y,a,b)
      const row={guard:name,group,code,edit:j?'Y':'X',a,b,angular_slack_deg:test.half/deg,feasible:+!!I}
      rows.push(row)
      tally.requests++
      assert.equal(!!I,test.half>0)
      stats.minDecisionGap=min(stats.minDecisionGap,abs(test.half/deg))
      if(!I)continue
      tally.feasible++
      const {lo,hi}=I, r=min(hi,max(lo,1))
      const attained=lo<1&&1<hi
      tally.attained+=+attained; tally.onlyInfimum+=+(!attained)
      const ds=branches(a,b,original.center-phase(X),phase(Y)-phase(X))
      tally.collapsedAlternate+=+(ds.length===1)
      stats.minEndpointFromOne=min(stats.minEndpointFromOne,abs(lo-1),abs(hi-1))
      const [sup,alt]=ds.map(d=>aspect(r,d)), opt=min(sup,alt??Infinity)
      const dBest=opt<sup-eps?ds[1]:ds[0]
      tally.alternateStrictlyBetter+=Number(opt<sup-eps)
      const pick=choose(I),replay=aspect(pick,.5)
      infs.push(sup);opts.push(opt);picks.push(replay)
      Object.assign(row,{lo,hi,r_inf:r,attained:+attained,supplementary:sup,alternate_d:ds[1],alternate:alt,
        either:opt,q_best:stretch(dBest),replay_r:pick,replay:replay})
      for(const [idx,B] of caps.entries()) {
        const allowed=ds.map(d=>capped(I,d,B))
        const valid=allowed.some(Boolean)
        tally.supplementary[idx]+=+!!allowed[0]
        tally.either[idx]+=+valid
        tally.restrictedQ[idx]+=+allowed.some((w,i)=>w&&stretch(ds[i])>=1&&stretch(ds[i])<=4)
        tally.replay[idx]+=+(replay<=B+eps)
        if(B<Infinity)for(const d of ds) {
          const diff=abs(aspect(r,d)-B)
          if(d!==.5||!attained||B!==3)stats.minCapDistance=min(stats.minCapDistance,diff)
          if(diff>eps)assert.equal(!!capped(I,d,B),aspect(r,d)<B)
        }
        if(B<Infinity)Object.assign(row,{['sup'+B]:+!!allowed[0],['any'+B]:+valid})
        if(valid) {
          const k=ds.indexOf(dBest),w=allowed[k]
          assert(w)
          for(const [l,v] of allowed.entries())if(v)verify(v.witness,ds[l],axes,a,b,rays,B)
          if(B<Infinity)Object.assign(row,{['r'+B]:w.witness,['d'+B]:ds[k]})
        }
      }
    }
  }
  function summarize(xs){
    xs.sort((x,y)=>x-y)
    return {min:xs[0],median:xs[Math.floor(.5*xs.length)],q95:xs[Math.floor(.95*xs.length)],max:xs.at(-1)}
  }
  assert.equal(tally.requests,1024)
  if(name==='plain') {
    assert.equal(tally.feasible,512)
    assert.deepEqual(tally.replay,[336,448,512])
  }
  counts.push({...tally,ratios:{supplementary:summarize(infs),either:summarize(opts),replay:summarize(picks)}})
}
assert(stats.maxCollapsedSine<1e-12&&stats.minBranchSine>1e-5)
assert(stats.minCapDistance>1e-5&&stats.minEndpointFromOne>1e-6&&stats.minDecisionGap>1e-5)
const report={inputs:{'design.json':digest(design),'episodes.csv':digest(csv)},caps:[3,9,'unbounded'],counts,stats}
const fields=[...new Set(rows.flatMap(Object.keys))]
out('frontier.csv',[fields.join(','),...rows.map(r=>fields.map(k=>r[k]??'').join(','))].join('\n')+'\n')
out('summary.json',JSON.stringify(report,null,2)+'\n')
console.log(JSON.stringify(report,null,2))
