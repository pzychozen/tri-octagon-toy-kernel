// Prescribed coaxial geometry in units of the folded panel width.
// A meridian cut suffices for the three circular tori. No force law is used.
export const sphereRadius = Math.sqrt(13/12 - Math.SQRT1_2)
export const panelDistance = Math.sqrt(3)/6
const tolerance = 1e-12
const {min,max,hypot,atan2,PI} = Math

export function fit({R,a,H,r,b,q,g}){
  const rim=R-a, top=H+a, hole=r-b
  const rise=H-g, spread=rim-q
  const valid=[R,a,H,r,b,q,g].every(Number.isFinite) &&
    a>=0 && b>=0 && g>=0 && q>=0 && r>b && rise>0 && spread>0
  const base={valid,rim,top,hole,sphereRadius,panelDistance}
  if(!valid)return {...base,clear:false,fits:false,slope:NaN,halfAngle:NaN,
    waistZ:NaN,waistRho:NaN,waistMargin:NaN,endMargin:NaN,coreMargin:NaN,
    endPairMargin:NaN,waistEndMargin:NaN,tubeMargin:NaN,sphereMargin:NaN,
    shellMargin:NaN,endPlaneMargin:NaN,clearance:NaN}

  // Nearest point of the finite generator to (r,0), projected by arclength.
  const len=hypot(spread,rise), cs=spread/len, sn=rise/len
  const s=max(0,min(len,(r-q)*cs-g*sn))
  const waistZ=g+s*sn, waistRho=q+s*cs
  const waistMargin=hypot(r-waistRho,waistZ)-b
  const coreMargin=hole-q
  // A widening generator terminates at the inner equator of its end torus.
  // Its projection of (R,H) is at or beyond that endpoint, so contact is exact.
  const endMargin=0
  const endPairMargin=2*(H-a)
  const waistEndMargin=hypot(R-r,H)-a-b
  const tubeMargin=min(endPairMargin,waistEndMargin)
  const clearance=min(waistMargin,coreMargin,tubeMargin)
  const clear=clearance>=-tolerance
  const sphereMargin=sphereRadius-max(hypot(R,H)+a,r+b)
  const shellMargin=panelDistance-r-b, endPlaneMargin=panelDistance-R-a
  const fits=clear && min(shellMargin,sphereMargin)>=-tolerance
  return {...base,slope:spread/rise,halfAngle:atan2(spread,rise)*180/PI,
    waistZ,waistRho,waistMargin,endMargin,coreMargin,endPairMargin,
    waistEndMargin,tubeMargin,clearance,sphereMargin,shellMargin,endPlaneMargin,clear,fits}
}
