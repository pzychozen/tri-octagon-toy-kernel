// A proposed dimensionless pressure experiment. The historical Lab state is read-only.
export const defaults=Object.freeze({R:Math.sqrt(3)/6,a:.032,H:.5,r:.115,b:.027,q:.012,g:.015,strength:.004,tilt:0,launch:.045})
const {sqrt,hypot,abs,min,max}=Math
// Azimuthally averaged softened inverse-square potential. Signed radius x is in a meridian.
export function field(p,x,z){
 let u=0,fx=0,fz=0
 for(let j=-1;j<=1;j++){
  const R=j?p.R:p.r,t=j?p.a:p.b,h=z-j*p.H,w=j?1+j*p.tilt:p.strength
  const A=x*x+R*R+h*h+t*t,D=((x-R)**2+h*h+t*t)*((x+R)**2+h*h+t*t)
  const potential=w/sqrt(D),f=2*potential/D
  u+=potential;fx+=f*x*(A-2*R*R);fz+=f*h*A
 }
 return {u,fx,fz}
}
export function stability({R,a,H,r,b,strength,tilt}){
 const A=R*R+a*a+H*H,B=r*r+b*b
 const outerX=4*(R*R-H*H-a*a)/A**3,outerZ=4*(3*H*H-R*R-a*a)/A**3
 const waistX=2*(r*r-b*b)/B**3,waistZ=-2/B**2
 const radial=outerX+strength*waistX,axial=outerZ+strength*waistZ
 const lo=-outerX/waistX,hi=-outerZ/waistZ,force=-4*tilt*H/A**2
 const equal=(outerZ-outerX)/(waistX-waistZ)
 const stable=abs(force)<1e-12&&radial>1e-9&&axial>1e-9
 const state=abs(force)>=1e-12?'displaced':min(abs(radial),abs(axial))<1e-9?'marginal':
    radial<=0?(axial<=0?'unstable':'radial'):axial<=0?'axial':'focus'
 return {radial,axial,lo,hi,force,equal,stable,state}
}
// Explicit overdamped flow with a fixed clock horizon. Cap each move in space,
// and halve the step until the potential has demonstrably not increased.
export function trace(p,x,z,{dt=.004,T=.8,save=true}={}){
 let t=0,k=0,v=field(p,x,z),status='time',maxRise=0
 const track=save?[[x,z,t]]:null
 while(t<T-1e-12&&k<6000){
   const speed=hypot(v.fx,v.fz)
   if(speed<1e-9){status='rest';break}
   let step=min(dt,T-t,.004/speed)
   let next,nx,nz
   for(let j=0;j<32;j++){
     nx=x+step*v.fx;nz=z+step*v.fz;next=field(p,nx,nz)
     if(next.u<=v.u-.05*step*speed*speed+2e-14*max(1,v.u))break
     step/=2
   }
   if(step<1e-13||!Number.isFinite(next.u)||next.u>v.u+1e-11*max(1,v.u)){status='unresolved';break}
   maxRise=max(maxRise,next.u-v.u)
   x=nx;z=nz;t+=step;v=next;k++
   if(save)track.push([x,z,t])
   if(abs(x)>p.R+p.a||abs(z)>p.H+p.a){status='escape';break}
 }
 if(k===6000)status='unresolved'
 const distance=hypot(x,z)
 return {x,z,t,k,track,status,maxRise,distance,inside:status!=='escape'&&status!=='unresolved'&&distance<=max(p.q,1e-5)}
}
// Each of three 120° directions is sampled above and below. No probe feels the others.
export function bundle(p,weights=[1,1,1],options={}){
 const paths=[]
 for(let i=0;i<3;i++)for(const side of [1,-1]){
   const d=p.launch*weights[i]
   const v=trace(p,d*Math.sqrt(.5),side*d*Math.sqrt(.5),options)
   paths.push({...v,i,side,phi:-Math.PI/6+i*2*Math.PI/3})
 }
 const hits=paths.filter(v=>v.inside).length,escapes=paths.filter(v=>v.status==='escape').length
 return {paths,hits,escapes,largest:max(...paths.map(v=>v.distance))}
}
export const range={minR:.052,maxR:.244,minS:.00008,maxS:.08}
export function atGrid(p,u,v){
 const {minR,maxR,minS,maxS}=range
 return {...p,r:minR+u*(maxR-minR),strength:minS*(maxS/minS)**v}
}
// Sections 8 and 10 of the adaptive-field notes, applied to this *toy* field.
// Stationary input x is a frozen point on x = a sin θ. No probe-time forcing.
// Keep the two operators' effects separate by linearity in the ring weights.
export function opposed(p,x=p.tilt){
 const c=1-x*x,m=Math.sqrt(c),base={...p,tilt:0},unbalanced={...p,tilt:x}
 const mid=stability(unbalanced),A=p.R*p.R+p.a*p.a+p.H*p.H
 // Equalize amplitudes at the same product. Divide by the new common scale
 // for a curvature sign test only. The center torus itself has not changed.
 const test=stability({...base,strength:p.strength/m})
 const atCenter=field(unbalanced,0,0).fz
 const cycleVariance=x**4/8
 return {x,c,m,atCenter,cycleVariance,forceRMS:Math.abs(x)*4*p.H/(Math.SQRT2*A*A),
         linearShift:mid.axial>1e-9?atCenter/mid.axial:null,
         afterKx:m*test.radial,afterKz:m*test.axial,afterStable:test.stable}
}
// Sample a three-dimensional ball around the waist. The comparison target
// is the unmodulated field at the same geometry, including the same waist.
export function spatialError(p,x=p.tilt,n=4){
 const radius=Math.min(.04,p.r-p.b,p.H-p.a)
 if(!(radius>0))return null
 const m=Math.sqrt(1-x*x),base={...p,tilt:0,strength:0}
 let odd=0,even=0,count=0
 for(let i=-n;i<=n;i++)for(let j=-n;j<=n;j++)for(let k=-n;k<=n;k++){
  if(i*i+j*j+k*k>n*n)continue
  const r=radius*Math.hypot(i,j)/n,z=radius*k/n
  const B=field(base,r,z),V=field({...base,tilt:x},r,z)
  odd+=(V.fx-B.fx)**2+(V.fz-B.fz)**2
  even+=(m-1)**2*(B.fx**2+B.fz**2)
  count++
 }
 return {count,radius,before:Math.sqrt(odd/count),after:Math.sqrt(even/count)}
}
// Fixed-product feedback. A controller sees direction at the origin only.
// u is a parametrization of the simulated actuators, not a measurement.
export function driven(p,u){
 const m=Math.sqrt(1-p.tilt*p.tilt),upper=m*Math.exp(u),lower=m*Math.exp(-u)
 const gain=(upper+lower)/2,tilt=(upper-lower)/(upper+lower)
 const normalized={...p,tilt,strength:p.strength/gain}
 const zForce=gain*field(normalized,0,0).fz
 return {upper,lower,gain,normalized,zForce}
}
export function correct(p,mode='sign',steps=12){
 const limit=Math.atanh(.25)
 let u=mode==='equal'?0:Math.atanh(p.tilt)
 for(let i=1;i<=steps;i++){
  if(mode==='unchanged'||mode==='equal')break
  const {zForce}=driven(p,u)
  const detector=mode==='deadband'&&Math.abs(zForce)<.5?0:Math.sign(zForce)
  const step=mode==='wideStep'?limit/2:limit/2**i
  u+=step*detector*(mode==='wrongSign'||(mode==='badFirst'&&i===1)?-1:1)
  u=Math.min(limit,Math.max(-limit,u))
 }
 return {u,...driven(p,u)}
}
