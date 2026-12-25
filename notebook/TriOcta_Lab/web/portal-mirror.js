// Isolated extension. Only the present wrapped angular separation reaches predict().
import {portalPhysics as P,target} from './portal-math.js'
import {prepared,free} from './portal-gate-math.js'
export const mirrorArms={H:'Historical · phase',I:'Instant · phase',Z:'Clamped · phase',N:'Clamped · norm'}
export const clockArms={sync:'A = B₁ = B₂',pair:'B₁ = B₂, A independent',ind:'All independent',fixed:'All fixed · residue 0'}
export const poses={mirror:'Opposite tilts',aligned:'Both aligned',same:'Equal tilts',reverse:'Reversed tilts'}
export const mirrorTimes=[0,1,4,16,60,128,256,1024,4096]
// The two local frames have opposite normals. The inverted first tangent
// flips, the second tangent stays fixed. Both cubes already own these faces.
export function faceFrames(layer){
  const unit=v=>v.map(x=>x/Math.hypot(...v))
  return [[6,5,3],[1,2,4]].map(ids=>{
    const pts=ids.map(i=>layer.points[i])
    const center=[0,1,2].map(i=>pts.reduce((a,v)=>a+v[i],0)/3)
    const n=unit(center),u=unit(pts[0].map((x,j)=>x-center[j]))
    const [x,y,z]=n,[a,b,c]=u,v=[y*c-z*b,z*a-x*c,x*b-y*a]
    const local=pts.map(p=>[u,v].map(e=>e.reduce((s,h,i)=>s+h*(p[i]-center[i]),0)))
    return {ids,pts,center,n,u,v,local}
  })
}
export function rngFor(seed){
  let v=seed>>>0
  function next(){
    v=(v+0x6D2B79F5)|0
    let t=Math.imul(v^(v>>>15),1|v)
    t=t+Math.imul(t^(t>>>7),61|t)^t
    return ((t^(t>>>14))>>>0)/4294967296
  }
  return next
}
export const wrapped=t=>Math.atan2(Math.sin(t),Math.cos(t))
export function startRows(seed,n=768){
  const rand=rngFor(seed)
  const normal=()=>Math.sqrt(-2*Math.log(rand()))*Math.cos(2*Math.PI*rand())
  return Array.from({length:n},()=>({bearing:Math.PI*(2*rand()-1),donor:2*rand()-1,
    a:Math.floor(rand()*4),b:Math.floor(rand()*4),c:Math.floor(rand()*4),
    shared:normal(),u:normal(),v:normal(),order:rand()>.5?1:-1}))
}
function place(s,tilt,bearing){
  const out=P.copy(s)
  for(const j of [0,2]){
    const a=tilt*(1-j)
    out.x[j]=Math.cos(a)*s.x[j]-Math.sin(a)*s.y[j]
    out.y[j]=Math.sin(a)*s.x[j]+Math.cos(a)*s.y[j]
  }
  P.transform(out,'turn',bearing-P.angle(out))
  return out
}
const bases=Array.from({length:4},(_,i)=>prepared('B',0,i,'Z'))
export function setup(cfg,row){
  const fixed=cfg.clock==='fixed',b=fixed?0:row.b,c=cfg.clock==='ind'?row.c:b
  const a=fixed?0:cfg.clock==='sync'?b:row.a
  const mode=cfg.arm==='N'?'Z':cfg.arm
  const donor=prepared('A',row.donor*cfg.width,a,mode)
  return {donor,mode,...receiverPair(cfg,row,b,c)}
}
export function receiverPair(cfg,row,b=row.b,c=cfg.clock==='ind'?row.c:b){
  const common=row.bearing+(cfg.shared||0)*row.shared
  const t=cfg.tilt??.3
  return {one:place(bases[b],cfg.pose==='aligned'?0:cfg.pose==='reverse'?-t:t,common+(cfg.sigma||0)*row.u),
    two:place(bases[c],cfg.pose==='aligned'?0:cfg.pose==='mirror'?-t:t,common+(cfg.sigma||0)*row.v)}
}
export function dual(prep,cfg,plan,sign,capture=false){
  const m=prep.mode,a=P.copy(prep.donor),left=P.copy(prep.one),right=P.copy(prep.two)
  P.transform(a,cfg.arm==='N'?'scale':'turn',sign*(cfg.arm==='N'?.01:.025))
  const inputs=[]
  for(const step of plan.steps){
    const rho=P.rho(a),pa=P.gate(a.h)
    const link=b=>step.enabled&&!cfg.blocked?[.03*pa*P.gate(b.h)*(rho-.5),-.1*(b.h-target)*pa]:[0,0]
    const f=link(left),g=cfg.identical?f:link(right)
    if(capture)inputs.push({rho,pa,f,g})
    P.step(left,f[0],-.3*(left.h-target)+f[1],.8,'Z')
    P.step(right,g[0],-.3*(right.h-target)+g[1],.8,'Z')
    free(a,m)
  }
  return tail(left,right,inputs,capture)
}
function tail(left,right,inputs,capture){
  const phases=[],states=[]
  let lag=0
  for(const tick of mirrorTimes){
    for(;lag<tick;lag++){free(left,'Z');free(right,'Z')}
    phases.push(wrapped(P.angle(left)-P.angle(right)))
    if(capture)states.push({tick,left:P.copy(left),right:P.copy(right)})
  }
  return {phases,inputs,states}
}
// A single fixed scalar threshold, and a piecewise constant discriminator of the same scalar.
// The latter stores only decision boundaries + output signs. No sample database at prediction.
export function fit(values,tree=true){
  const center=Math.atan2(values.reduce((s,r)=>s+Math.sin(r[0]),0),values.reduce((s,r)=>s+Math.cos(r[0]),0))
  const data=values.map(([v,s])=>[wrapped(v-center),s]).sort((a,b)=>a[0]-b[0])
  if(!tree){
    const means=[-1,1].map(s=>data.reduce((z,r)=>r[1]===s?z+r[0]:z,0)*2/data.length)
    const sign=Math.abs(means[1]-means[0])<1e-12?0:Math.sign(means[1]-means[0])
    return {center,rule:{cut:(means[0]+means[1])/2,low:-sign,high:sign}}
  }
  const node=(d,depth)=>{
    const n=d.length,total=d.reduce((a,r)=>a+r[1],0)
    if(depth===0||n<24||Math.abs(total)===n)return Math.sign(total)
    let left=0,best=6,index=0
    for(let i=1;i<n;i++){
      left+=d[i-1][1]
      if(i<12||n-i<12||d[i][0]-d[i-1][0]<2e-12)continue
      const gain=left**2/i+(total-left)**2/(n-i)-total**2/n
      if(gain>best){best=gain;index=i}
    }
    if(!index)return Math.sign(total)
    return {cut:(d[index][0]+d[index-1][0])/2,low:node(d.slice(0,index),depth-1),high:node(d.slice(index),depth-1)}
  }
  return {center,rule:node(data,6)}
}
export function predict(phase,model){
  const x=wrapped(phase-model.center)
  let m=model.rule
  while(typeof m!=='number'){
    if(Math.abs(x-m.cut)<=1e-12)return 0
    m=x<m.cut?m.low:m.high
  }
  return m
}
export function score(rows,rule){
  let correct=0,ties=0
  for(const [x,s] of rows){
    const y=predict(x,rule)
    if(!y)ties++
    else if(y===s)correct++
  }
  return {correct,ties,wrong:rows.length-correct-ties,accuracy:(correct+ties*.5)/rows.length}
}
