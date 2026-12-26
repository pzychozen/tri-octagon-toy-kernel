// Independent 3-D ring-element quadrature, including two different field controls.
import assert from 'node:assert/strict'
import {field,stability} from '../web/focus-field.js'

const N=1024
const circle=Array.from({length:N},(_,i)=>{
  const phi=2*Math.PI*(i+.371)/N
  return [Math.cos(phi),Math.sin(phi)]
})
const ref={R:Math.sqrt(3)/6,a:.032,H:.5,r:.115,b:.027,strength:.004,tilt:0}
const errors={potential:0,force:0,finiteDifference:0,curvature:0,threshold:0,trace:0,quartic:0}
function check(key,test,reference,tol){
  const e=Math.abs(test-reference)/Math.max(1,Math.abs(reference))
  assert(e<=tol,key+' mismatch '+test+' vs '+reference+' scaled error '+e)
  errors[key]=Math.max(errors[key],e)
}
function sample(p,x,z,q=1,soft=true){
  const {R,a,H,r,b,strength,tilt}=p
  let u=0,fx=0,fz=0,xx=0,yy=0,zz=0
  for(const [radius,h,t,w] of [[R,H,a,1+tilt],[R,-H,a,1-tilt],[r,0,b,strength]]){
    for(const [co,si] of circle){
      const dx=x-radius*co,dy=-radius*si,dz=z-h
      const s=dx*dx+dy*dy+dz*dz+(soft?t*t:0)
      const v=w/N*s**(-q),k=2*q*v/s,c=2*(q+1)/s
      u+=v
      fx+=k*dx;fz+=k*dz
      xx+=k*(c*dx*dx-1)
      yy+=k*(c*dy*dy-1)
      zz+=k*(c*dz*dz-1)
    }
  }
  return {u,fx,fz,xx,yy,zz}
}
function derivative(f,h){
  return (f(-2*h)-8*f(-h)+8*f(h)-f(2*h))/(12*h)
}
const fixtures=[ref,{...ref,a:.048},
  {...ref,R:.25,a:.032,H:.43,r:.082,b:.014,strength:0},
  {...ref,R:.315,a:.029,H:.46,r:.165,b:.043,strength:.021},
  {...ref,r:.103,b:.084,strength:.01},
  {...ref,r:.048,b:.008,strength:.0002}]
let locations=0,controls=0
for(const p of fixtures){
  const s=stability(p),v=sample(p,0,0)
  for(const value of [v.xx,v.yy])check('curvature',s.radial,value,1e-10)
  check('curvature',s.axial,v.zz,1e-10)
  // Reconstruct both threshold roots from the sampled rigid and unit-strength fields.
  const ends=sample({...p,strength:0},0,0),one=sample({...p,strength:1},0,0)
  const lo=-ends.xx/(one.xx-ends.xx),hi=-ends.zz/(one.zz-ends.zz)
  check('threshold',s.lo,lo,1e-12)
  check('threshold',s.hi,hi,1e-12)
  assert.equal(lo<hi,(p.H**2-p.a**2)*p.r**2>(2*p.H**2-p.R**2)*p.b**2)
  for(const strength of [lo*.8,(lo+hi)/2,hi*1.15]){
    const q={...p,strength},k=sample(q,0,0)
    assert.equal(k.xx>0&&k.yy>0&&k.zz>0,strength>lo&&strength<hi)
    const unsmoothed=sample(q,0,0,.5,false)
    const softened=sample(q,0,0,.5,true)
    check('trace',unsmoothed.xx+unsmoothed.yy+unsmoothed.zz,0,1e-9)
    assert(softened.xx+softened.yy+softened.zz<0)
    controls++
  }
  for(const tilt of [0,.07,-.11]){
    const q={...p,tilt},h=.001*Math.min(p.a,p.b)
    const points=[[0,0],[.29*p.r,-.032],[p.r,0],[-.8*p.r,p.b],
                  [p.R,p.H],[-p.R,p.H+.5*p.a],[p.R,-p.H],[.49,.205]]
    for(const [x,z] of points){
      const exact=field(q,x,z),approx=sample(q,x,z)
      check('potential',exact.u,approx.u,1e-10)
      for(const key of ['fx','fz'])check('force',exact[key],approx[key],1e-9)
      // Differentiate the sampled energy, independent of the implementation gradient.
      check('finiteDifference',exact.fx,-derivative(t=>sample(q,x+t,z).u,h),2e-6)
      check('finiteDifference',exact.fz,-derivative(t=>sample(q,x,z+t).u,h),2e-6)
      locations++
    }
    const center=field(q,0,0)
    check('force',center.fx,0,1e-10)
    check('force',center.fz,-4*tilt*p.H/(p.R**2+p.H**2+p.a**2)**2,1e-10)
  }
}
// The flat Hessian directions are quartic at both representative boundary pairs.
const benchmarks=[]
for(const p of fixtures.slice(0,2)){
  const {R,a,H,r,b}=p
  const {lo,hi,equal}=stability(p)
  const matched=stability({...p,strength:equal})
  check('curvature',matched.radial,matched.axial,1e-12)
  assert(matched.radial>0)
  const A=R**2+a**2+H**2,B=r**2+b**2
  const radial4=(3*(A-2*R**2)**2-A**2)/A**5+lo*(3*(B-2*r**2)**2-B**2)/(2*B**5)
  const axial4=2*(A**2-12*H**2*A+16*H**4)/A**5+hi/B**3
  for(const [strength,key,expected] of [[lo,'fx',radial4],[hi,'fz',axial4]]){
    assert(expected>0)
    const at=t=>{
      const v=sample({...p,strength},key==='fx'?t:0,key==='fz'?t:0)
      return -v[key]/(4*t**3)
    }
    // Remove the leading quadratic error of this force quotient.
    check('quartic',(4*at(.001)-at(.002))/3,expected,1e-6)
  }
  // Find the two different symmetry-breaking branches just outside the interval.
  const split={}
  const cases=[[lo-1e-7,'fx',radial4],[hi+1e-7,'fz',axial4]]
  if(p===ref)cases.push([.00175,'fx',radial4],[.008,'fz',axial4])
  for(const [strength,key,C] of cases){
    const params={...p,strength}
    const cur=sample(params,0,0)
    const axis=key==='fz'
    const estimate=Math.sqrt(-(axis?cur.zz:cur.xx)/(4*C))
    const at=t=>sample(params,axis?0:t,axis?t:0)
    let l=estimate*.9,h=estimate*1.1
    assert(at(l)[key]>0&&at(h)[key]<0)
    for(let j=0;j<32;j++){
      const t=(l+h)/2
      if(at(t)[key]>0)l=t
      else h=t
    }
    const x=(l+h)/2,s=at(x)
    if(strength===.00175)check('threshold',x,.0310995291247,1e-10)
    else if(strength===.008)check('threshold',x,.0318023342038,1e-10)
    else assert(Math.abs(x/estimate-1)<1e-4)
    assert(s.xx>0&&s.zz>0)
    if(axis)assert(s.yy>0)
    else assert(Math.abs(s.yy)<1e-8)
    split[key]??=x
  }
  benchmarks.push({a,lo,hi,equal,radial4,axial4,ringRadius:split.fx,axialOffset:split.fz})
}
// The axial and radial thresholds both scale as r^4 at fixed b/r.
const base=stability(ref)
assert(base.lo<ref.strength&&ref.strength<base.hi)
for(const scale of [.6,.9,1.1,1.6]){
  const scaled=stability({...ref,r:ref.r*scale,b:ref.b*scale})
  for(const k of ['lo','hi'])check('threshold',scaled[k],base[k]*scale**4,1e-12)
}
console.log('Ring quadrature passed',{samplesPerRing:N,locations,controls,benchmarks,errors})
