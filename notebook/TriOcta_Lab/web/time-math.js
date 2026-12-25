// Independent paired trajectories from notebook 035. Units are radians and updates.
export const TAU=2*Math.PI
export const grid={lo:1.5,hi:6,left:.03,right:.2,rows:24,cols:24}
export function node(g,i,j){
  const n=g.rows-1
  return {k:i===0?g.lo:i===n?g.hi:((n-i)*g.lo+i*g.hi)/n,
    w:j===g.cols-1?g.right:g.left*(g.right/g.left)**(j/(g.cols-1))}
}
export const ref={...node(grid,17,18),R:.618,d:1e-6,nu:.08,E:.24476,A:1,T:12000,aligned:false}
export const cases=[
  ['Original grid · 24 rows',ref],
  ['Rounded caption',{...ref,k:4.83,w:.132}],
  ...[[93,47,18],[369,89,5],[1473,515,13]].map(([rows,i,j])=>[
    rows.toLocaleString('en-US')+' rows · '+(rows===1473?'after clip':'before clip'),
    {...ref,...node({...grid,rows},i,j)}])
]
export const names={offset:'Own offset',shared:'Shared replay',external:'External',accum:'Accumulated'}
export const clamp=(v,lo,hi)=>Math.max(lo,Math.min(hi,v))
const drive=(p,f)=>Math.sin(p.E+p.A*Math.sin(f))
const update=(p,r,f)=>r+p.nu*(1-r)*drive(p,f)
const warp=(p,r)=>p.k*Math.tan(r-p.R) // 0≤r,R≤1, hence the historical tan cap of 20 never binds.
function arrays(keys,n){
  return Object.fromEntries(keys.split(' ').map(key=>[key,new Float64Array(n)]))
}
// Tick t denotes the interval [t,t+1]. Clip t describes the arrival at t.
// Center is the unperturbed trajectory under the same rule as the pair.
export function pair(p,rule){
  const {T,R,d,w}=p
  const a=arrays('minus plus center fm fp fc gap gain tick clip',T+1)
  const {minus,plus,center,fm,fp,fc,gap,gain,tick,clip}=a
  const own=rule==='offset',acc=rule==='accum'
  minus[0]=R-d;plus[0]=R+d;center[0]=R
  if(acc&&p.aligned){fm[0]=warp(p,minus[0]);fp[0]=warp(p,plus[0])}
  const ev={peak:0,phase:0,reverse:null,clip:null,recover:null,equal:null}
  tick[T]=NaN
  for(let t=0;t<=T;t++){
    if(!acc){
      fc[t]=w*t+(rule==='external'?0:warp(p,center[t]))
      fm[t]=own?w*t+warp(p,minus[t]):fc[t]
      fp[t]=own?w*t+warp(p,plus[t]):fc[t]
    }
    gap[t]=own?p.k*(Math.tan(plus[t]-R)-Math.tan(minus[t]-R)):fp[t]-fm[t]
    gain[t]=t?Math.abs(plus[t]-minus[t])/(2*d):1
    if(gain[t]>gain[ev.peak])ev.peak=t
    if(Math.abs(gap[t])>Math.abs(gap[ev.phase]))ev.phase=t
    if(ev.equal==null&&minus[t]===plus[t])ev.equal=t
    if(t===T)break
    const l=update(p,minus[t],fm[t]),r=update(p,plus[t],fp[t])
    minus[t+1]=clamp(l,0,1);plus[t+1]=clamp(r,0,1)
    center[t+1]=clamp(update(p,center[t],fc[t]),0,1)
    if(l<0||r<0){
      clip[t+1]=(l<0?1:0)+(r<0?2:0)
      ev.clip??=t+1
    }
    if(acc){
      tick[t]=w+warp(p,center[t])
      fm[t+1]=fm[t]+w+warp(p,minus[t]);fp[t+1]=fp[t]+w+warp(p,plus[t])
      fc[t+1]=fc[t]+w+warp(p,center[t])
    }else tick[t]=rule==='external'?w:w+warp(p,center[t+1])-warp(p,center[t])
    if(tick[t]<0)ev.reverse??=t
  }
  if(gain[ev.peak]>1)for(let i=ev.peak+1;i<=T;i++){
    if(gain[i]<=1){ev.recover=i;break}
  }
  if(!gap[ev.phase])ev.phase=null
  return {...a,ev,rule}
}
// Fast single-cell path. Identical offset states share every future phase.
export function cell(p){
  let m=p.R-p.d,b=p.R+p.d,gain=1,peak=0,clip=null,equal=null
  for(let t=0;t<p.T;t++){
    const x=update(p,m,p.w*t+warp(p,m)),y=update(p,b,p.w*t+warp(p,b))
    if(clip==null&&(x<0||y<0))clip=t+1
    m=clamp(x,0,1);b=clamp(y,0,1)
    if(m===b){equal=t+1;break}
    const g=Math.abs(b-m)/(2*p.d)
    if(g>gain){gain=g;peak=t+1}
  }
  return {k:p.k,w:p.w,gain,peak,clip,equal}
}
export function bands(cells,g,threshold){
  return Array.from({length:g.cols},(_,j)=>{
    const ranges=[]
    let inside=false
    for(let i=0;i<g.rows;i++){
      const hit=cells[i*g.cols+j].gain>=threshold
      if(hit&&!inside)ranges.push([i,i])
      if(hit)ranges.at(-1)[1]=i
      inside=hit
    }
    return ranges
  })
}

// Smooth interior flow. The sampling interval h is for the local spectrum only.
export const smooth={...ref,alpha:2,h:1}
export const rate=(p,r)=>p.w+p.k*Math.tanh(p.alpha*(r-p.R))/Math.tanh(p.alpha)
export function geometry(p){
  const {alpha,R,w,k,nu,E,A,h}=p
  const stall=w*Math.tanh(alpha)/Math.tanh(alpha*R)
  const rc=k>stall?R+Math.atanh(-w*Math.tanh(alpha)/k)/alpha:null
  if(!(rc>0&&rc<1&&Math.abs(E)<A))return {stall,rc}
  const angle=Math.asin(E/A)
  const grad=k*alpha/Math.tanh(alpha)/Math.cosh(alpha*(rc-R))**2
  const sigma=Math.sqrt(nu*(1-rc)*A*Math.cos(angle)*grad)
  const map=(phi,q)=>{
    const B=(Math.PI+1)*q
    return {phi,q,B,valid:Math.abs(B)<=11&&Math.abs(Math.abs(q)-1)>16*Number.EPSILON}
  }
  return {stall,rc,sigma,center:map(Math.PI+angle,Math.cos(h*sigma)),saddle:map(-angle,Math.cosh(h*sigma))}
}
// 16-point Gauss-Legendre quadrature, splitting longer intervals.
const roots=[.09501250983763744,.2816035507792589,.4580167776572274,.6178762444026438,.755404408355003,.8656312023878318,.9445750230732326,.9894009349916499]
const weights=[.1894506104550685,.1826034150449236,.16915651939500254,.14959598881657673,.12462897125553387,.09515851168249278,.06225352393864789,.027152459411754095]
function quad(f,a,b){
  const n=Math.max(1,Math.ceil(Math.abs(b-a)/1.2)),h=(b-a)/(2*n)
  let s=0
  for(let i=0;i<n;i++){
    const m=a+(2*i+1)*h
    for(let j=0;j<8;j++){
      const d=roots[j]*h
      s+=weights[j]*(f(m-d)+f(m+d))
    }
  }
  return h*s
}
export function invariant(p){
  const a=-Math.log1p(-p.R)
  const radial=u=>rate(p,-Math.expm1(-u)),angular=f=>p.nu*drive(p,f)
  const period=quad(angular,0,TAU)
  const U=r=>quad(radial,a,-Math.log1p(-r))
  const V=f=>{
    const turns=Math.trunc(f/TAU)
    return turns*period+quad(angular,0,f-turns*TAU)
  }
  return {U,V,H:(r,f)=>U(r)-V(f)}
}
// RK4 with simultaneous r,φ stages. No discrete floor in the smooth model.
function advance(p,y,dt){
  const dr=(r,f)=>p.nu*(1-r)*drive(p,f)
  const [r,f]=y
  const u=dt*dr(r,f),v=dt*rate(p,r)
  const a=dt*dr(r+u/2,f+v/2),b=dt*rate(p,r+u/2)
  const c=dt*dr(r+a/2,f+b/2),d=dt*rate(p,r+a/2)
  const e=dt*dr(r+c,f+d),g=dt*rate(p,r+c)
  y[0]=r+(u+2*a+2*c+e)/6;y[1]=f+(v+2*b+2*d+g)/6
  return y[0]>0&&y[0]<1
}
export function trajectory(p,r,f){
  const {U,V,H}=invariant(p),a=arrays('rho phi speed value error gain',1201)
  const y=[r,f],m=[r-p.d,f],b=[r+p.d,f],h0=H(r,f)
  let last=0,maxError=0,peak=0,valid=true
  for(let t=0;t<=1200;t++){
    if(t)for(let j=0;j<20;j++){
      if(!advance(p,y,.005)){valid=false;break}
      if(valid)valid=advance(p,m,.005)&&advance(p,b,.005)
    }
    if(!(y[0]>0&&y[0]<1))break
    a.rho[t]=y[0];a.phi[t]=y[1];a.speed[t]=rate(p,y[0])
    a.value[t]=H(...y);a.error[t]=a.value[t]-h0
    maxError=Math.max(Math.abs(a.error[t]),maxError)
    a.gain[t]=valid?(t?Math.abs(b[0]-m[0])/(2*p.d):1):NaN
    if(a.gain[t]>a.gain[peak])peak=t
    last=t
  }
  return {...a,U,V,H,last,peak,maxError,geo:geometry(p),valid}
}
