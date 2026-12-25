// Flow lab observations. No TORMENT state updates occur here.
export const phi=(1+Math.sqrt(5))/2,turn=2*Math.PI
const inv3=1/Math.sqrt(3),inv6=1/Math.sqrt(6),inv2=Math.SQRT1_2
const basis=[[inv3,inv3,inv3],[2*inv6,-inv6,-inv6],[0,inv2,-inv2]]
const valid=v=>v&&v.length===6&&v.every(Number.isFinite)
function unit(v){
  if(!valid(v))return null
  const scale=Math.max(...v.map(Math.abs))
  if(!scale)return null
  const a=v.map(x=>x/scale),s=Math.hypot(...a)
  return {u:a.map(x=>x/s),logK:2*(Math.log10(s)+Math.log10(scale))}
}
function reflect(v){
  const a=(v[0]+v[2]+v[4])*2/3,b=(v[1]+v[3]+v[5])*2/3
  return v.map((x,i)=>(i%2?b:a)-x)
}
function projector(u){
  return Array.from({length:9},(_,k)=>{
    const i=2*Math.floor(k/3),j=2*(k%3)
    return [u[i]*u[j]+u[i+1]*u[j+1],u[i+1]*u[j]-u[i]*u[j+1]]
  })
}
function transform(D){
  return D.map((_,k)=>{
    const r=basis[Math.floor(k/3)],s=basis[k%3]
    let re=0,im=0
    for(let l=0;l<9;l++){
      const w=r[Math.floor(l/3)]*s[l%3]
      re+=D[l][0]*w;im+=D[l][1]*w
    }
    return [re,im]
  })
}
const combine=(a,b,w)=>a.map((z,i)=>z.map((v,k)=>v*w+(1-w)*b[i][k]))
const sumSquares=a=>a.reduce((s,[x,y])=>s+x*x+y*y,0)
export function matrices(v,next,eta,channels=false,sectorBasis=false){
  const s=unit(v),t=unit(next)
  if(!s)return null
  let raw=projector(s.u)
  const ref=channels?raw.map((z,i)=>i%4?[0,0]:z):combine(raw,projector(reflect(s.u)),.5)
  let filtered=combine(raw,ref,eta),pair=t?combine(raw,projector(t.u),.5):null
  const error=pair?Math.sqrt(sumSquares(filtered.map(([x,y],i)=>[x-pair[i][0],y-pair[i][1]]))):null
  if(sectorBasis){
    raw=transform(raw);filtered=transform(filtered)
    if(pair)pair=transform(pair)
  }
  return {raw,filtered,pair,error}
}
function detector(u,c,s){
  const x=u[0]+c*(u[2]+u[4])+s*(u[3]-u[5])
  const y=u[1]+c*(u[3]+u[5])-s*(u[2]-u[4])
  return (x*x+y*y)/3
}
function dotSquared(u,v){
  let x=0,y=0
  for(let i=0;i<6;i+=2){
    x+=u[i]*v[i]+u[i+1]*v[i+1]
    y+=u[i]*v[i+1]-u[i+1]*v[i]
  }
  return Math.min(1,x*x+y*y)
}
function blank(n,keys){return Object.fromEntries(keys.split(' ').map(k=>[k,Array(n).fill(null)]))}
export function observe(omega){
  const n=omega.length
  const a=blank(n,'logK p1 center A B power sector pair pairPurity sectorPurity channelPurity sectorError')
  let prev=null
  omega.forEach((v,j)=>{
    const s=unit(v)
    if(!s){prev=null;return}
    const {u,logK}=s
    a.logK[j]=logK
    const p1=a.p1[j]=u[0]**2+u[1]**2
    const c=a.center[j]=detector(u,1,0)
    a.A[j]=detector(u,-.5,Math.sqrt(3)/2)
    a.B[j]=detector(u,-.5,-Math.sqrt(3)/2)
    const y=a.power[j]=detector(u,-1,0)
    a.sector[j]=(4*p1+6*y-c)/9
    a.sectorPurity[j]=c*c+(1-c)**2
    a.channelPurity[j]=p1*p1+(u[2]**2+u[3]**2)**2+(u[4]**2+u[5]**2)**2
    if(prev){
      a.pair[j-1]=(a.power[j-1]+y)/2
      a.pairPurity[j-1]=(1+dotSquared(prev,u))/2
      a.sectorError[j-1]=a.pair[j-1]-a.sector[j-1]
    }
    prev=u
  })
  return a
}
export function filterPowers(a,eta,channels=false){
  const blend=(source,target)=>source.map((x,j)=>x==null?null:eta*x+(1-eta)*(channels?1/3:target[j]))
  const selected=blend(a.power,a.sector)
  return {...a,selected,faceA:blend(a.A,a.A),faceB:blend(a.B,a.B),
    purity:(channels?a.channelPurity:a.sectorPurity).map(p=>p==null?null:p+eta**2*(1-p)),
    error:a.pair.map((p,i)=>p==null?null:p-selected[i])}
}
// Real spatial mode of the linearized SRG model. Gamma is the feedback gain.
export function spectrum({a,rho,gamma}){
  const leak=1-rho,T=a+rho,d=a*rho-gamma*leak
  const disc=(a-rho)**2+4*gamma*leak
  const D=Math.abs(disc)<1e-14?0:disc
  const x=T/2,z=Math.sqrt(Math.abs(D))/2
  const roots=D<0?[[x,z],[x,-z]]:[[x+z,0],[x-z,0]]
  const radius=Math.max(...roots.map(r=>Math.hypot(...r)))
  const angle=D<0?Math.atan2(z,x):null
  const stability=radius>1+1e-12?'Growing':radius<1-1e-12?'Decaying':D===0?'Defective · unit root':'Unit boundary'
  const kind=D<0?'Complex pair':D===0?'Repeated root':roots[1][0]<0?'Real · sign flip':'Real pair'
  return {T,d,D,roots,radius,angle,stability,kind,kappa:gamma/leak,
    loss:angle?-Math.log(radius)/angle:null}
}
export function closures(p){
  const {a,rho}=p,leak=1-rho
  const edge=-((a-rho)**2)/(4*leak),gold=phi*leak
  return {edge,gold,lo:-1+phi*leak*leak/(1+rho),hi:1-gold,
    rows:[p.gamma,edge,gold].map(gamma=>({gamma,...spectrum({...p,gamma})}))}
}
export function modeSeries(p,gamma=p.gamma){
  const {a,rho,x0,m0}=p
  let x=x0,m=m0
  const data=blank(61,'x m norm')
  for(let j=0;j<=60;j++){
    data.x[j]=x;data.m[j]=m;data.norm[j]=Math.hypot(x,m)
    const xn=a*x+gamma*m
    m=(1-rho)*x+rho*m;x=xn
  }
  return data
}
// One isotropic plane, initial (1,0). h indexes a ray in the t,tau plane.
export function dualSeries({lambda,b,d}){
  const a=blank(181,'h t tau x m norm angle score golden')
  for(let j=0;j<=180;j++){
    const h=a.h[j]=j*turn/180,t=a.t[j]=b*h,tau=a.tau[j]=d*h
    const radius=a.norm[j]=Math.exp(lambda*tau),angle=a.angle[j]=lambda*t
    a.x[j]=radius*Math.cos(angle);a.m[j]=radius*Math.sin(angle)
    a.score[j]=.5*lambda*radius**2
    a.golden[j]=b===0?null:Math.exp(lambda*phi*t)
  }
  return a
}

// Notebook 034. Use x for the lock, z for its square. The coefficient
// of x² is -sign*B in both polynomials. No kernel state enters this map.
export function lockPoint(A,B,sign=1){
  if(!(A>1 && Number.isFinite(A) && Number.isFinite(B) && (sign===1||sign===-1)))
    throw RangeError('Locks require finite A > 1, finite B and a sign of ±1.')
  const E=A+1, b=sign*B, q=b/E, t=Math.abs(q), a=2*q
  const edge=Math.abs(t-1)<=16*Number.EPSILON
  const plus=edge&&q>0?null:4*(A-1)/Math.abs(E-b)
  // At q = ±1 the candidates from the repeated root are 0/0 in f.
  if(edge)return {A,B,q,a,plus,region:'excluded',roots:[],squares:[],modal:null,
    theta:null,inner:null,outer:null,minus:null,estimate:null,error:null}
  const unit=t<1
  const theta=Math.acos(Math.max(-1,Math.min(1,q)))/2
  const outer=unit?1:Math.sqrt(t+Math.sqrt((t-1)*(t+1)))
  const inner=1/outer
  // Order the four points as two opposite pairs. Pair 0 squares to
  // the upper eigenvalue inside the circle and the larger modulus outside.
  const x=unit?Math.sqrt((1+q)/2):q>0?outer:0
  const y=unit?Math.sqrt((1-q)/2):q<0?outer:0
  const u=unit?x:q>0?inner:0
  const v=unit?-y:q<0?inner:0
  const roots=[[x,y],[-x,-y],[u,v],[-u,-v]]
  const squares=[roots[0],roots[2]].map(([r,i])=>[r*r-i*i,2*r*i])
  const minus=4*E/((A-1)*outer)
  const estimate=unit?Math.asin(Math.sqrt(Math.min(1,8/(plus*minus)))):null
  const modal=spectrum({a,rho:0,gamma:-1})
  return {A,B,q,a,plus,minus,region:unit?'unit':q>0?'real':'imaginary',
    roots,squares,modal,theta,inner,outer,estimate,error:unit?estimate-theta:null}
}

// Unrounded binary64 inputs from notebook 034, log_runs.zip. Positive-side
// logS_control_str for (plus, minus), indexed by thousandths of delta.
const logPairs={
  b:{1:[1.7955612534318728,2.0458249910332893],10:[1.8019090891668788,2.0458249910332889],
    100:[1.8677073468317646,2.0458249910332889]},
  anti:{1:[1.7939210643900783,2.0455995816718722],10:[1.7855630395099191,2.0435780566731396],
    100:[1.7090131975009193,2.0240465663919252]}
}
export function lockSweep(A,B,sign,path){
  if(!['b','anti','fixed'].includes(path))throw RangeError('Unknown lock control')
  const points=[],series={},base=lockPoint(A,B,sign)
  const archive=A===Math.PI&&B===Math.E&&sign===1&&path!=='fixed'?logPairs[path]:null
  const degrees=180/Math.PI
  const add=(name,v)=>(series[name]??=[]).push(v)
  const angle=v=>v==null?null:v*degrees
  const deltaAngle=p=>p.theta==null||base.theta==null?null:angle(p.theta-base.theta)
  for(let j=0;j<=100;j++){
    const d=j/1000
    const bOnly=lockPoint(A,B+d,sign)
    const antisym=lockPoint(A+d,B-d,sign)
    const p=path==='b'?bOnly:path==='anti'?antisym:lockPoint(A+d,B*(1+d/(A+1)),sign)
    points.push(p)
    add('delta',d);add('A',p.A);add('B',p.B);add('region',p.region)
    add('theta_deg',angle(p.theta));add('change_deg',deltaAngle(p))
    add('b_only_deg',deltaAngle(bOnly));add('antisym_deg',deltaAngle(antisym))
    add('radius_outer',p.outer);add('radius_inner',p.inner)
    add('outer_drift',p.outer==null?null:p.outer-1)
    add('inner_drift',p.inner==null?null:1-p.inner)
    add('S_plus',p.plus);add('S_minus_outer',p.minus)
    add('estimate_deg',angle(p.estimate));add('error_rad',p.error)
    const logs=archive?.[j]
    add('logged_lnS_plus',logs?.[0]??null);add('logged_lnS_minus',logs?.[1]??null)
    const logged=logs?Math.asin(Math.sqrt(8*Math.exp(-logs[0]-logs[1]))):null
    add('logged_theta_deg',angle(logged));add('logged_error_rad',logged==null?null:logged-p.theta)
    add('mode_a',p.modal?p.a:null)
    for(let i=0;i<4;i++){
      add('x'+(i+1)+'_re',p.roots[i]?.[0]??null);add('x'+(i+1)+'_im',p.roots[i]?.[1]??null)
    }
    for(let i=0;i<2;i++){
      add('square'+(i+1)+'_re',p.squares[i]?.[0]??null);add('square'+(i+1)+'_im',p.squares[i]?.[1]??null)
    }
  }
  return {points,series,hasArchive:!!archive}
}
