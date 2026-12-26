// Independent controller. Inputs are the two current unit lines, existing
// column map, one edit selector and measured powers on the selected line.
// No second pair, absolute phases, labels, data files, random values or clocks.
const dot=([a,b],[c,d])=>a*c+b*d
const det=([a,b],[c,d])=>a*d-b*c
const plus=([a,b],[c,d])=>[a+c,b+d]
const mul=([a,b],[x,y])=>[a*x-b*y,b*x+a*y]
const minus=([a,b],[x,y])=>[a-x,b-y]
const perp=([x,y])=>[-y,x]
const unit=v=>v.map(x=>x/Math.hypot(...v))
const apply=(T,[x,y])=>unit([T[0][0]*x+T[1][0]*y,T[0][1]*x+T[1][1]*y])
const half=(u,v)=>Math.hypot(...minus(u,v))/Math.hypot(...plus(u,v))

export function shape(T,U){
  const [u,v]=U.map(unit)
  if(!det(u,v)||!(det(...T)>0)) return null
  // tan(alpha/2) via chord lengths avoids cancellation in 1 - cos(alpha).
  const q=half(u,v)*half(apply(T,u),apply(T,v))
  if(!(q>0&&Number.isFinite(q))) return null
  // Either orientation of the bisector works. Use the longer of u+v
  // and a right angle rotation of u-v, especially near opposite lines.
  const p=unit(dot(u,v)<0?perp(minus(u,v)):plus(u,v)), n=perp(p)
  const l=Math.sqrt(q)
  const B=[0,1].map(j=>p.map((x,k)=>l*p[j]*x+n[j]*n[k]/l))
  if(!(det(...B)>0)) return null
  return {q,B}
}

export function control(T,U,edit,measurement){
  const next=shape(T,U)
  if(!next) return null
  const {q,B}=next
  const [a,b,c]=measurement
  // Phase from the measured first Fourier component, with an arbitrary
  // common scale of two. The imaging map is a pair of real columns.
  const r=2*a-b-c, i=Math.sqrt(3)*(b-c)
  if(!(Math.hypot(r,i)>2e-9)) return null
  const from=mul(apply(T,U[edit]),[r,i])
  const to=mul(apply(B,U[edit]),[-r,i])
  const turn=Math.atan2(det(from,to),dot(from,to))
  return {q,T:B,turn}
}
