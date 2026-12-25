// Local finite-entry check for TURN. Independent of the floating observer.
// All interval endpoints below are signed integers in units of 2^-320.
// Each operation rounds outwards. No Math.sin, Math.atan or floating roots.
import assert from 'node:assert/strict'

const S=1n<<320n
const floor=(x,y)=>x>=0n ? x/y : -((-x+y-1n)/y)
const ceil=(x,y)=>-floor(-x,y)
const Q=(a,b=1n)=>[floor(a*S,b),ceil(a*S,b)]
const zero=Q(0n)
const plus=([a,b],[c,d])=>[a+c,b+d]
const minus=([a,b],[c,d])=>[a-d,b-c]
const sum=terms=>terms.reduce(plus,zero)
const least=xs=>xs.reduce((x,y)=>x<y?x:y)
const greatest=xs=>xs.reduce((x,y)=>x>y?x:y)
function times([a,b],[c,d]) {
  const v=[a*c,a*d,b*c,b*d]
  return [floor(least(v),S),ceil(greatest(v),S)]
}
function ratio(x,[c,d]) {
  assert(c>0n && d>=c)
  return times(x,[floor(S*S,d),ceil(S*S,c)])
}
function rootFloor(n) {
  assert(n>0n)
  let r=1n<<BigInt(Math.ceil(n.toString(2).length/2))
  while(r*r>n) r=(r+n/r)/2n
  assert(r*r<=n && (r+1n)**2n>n)
  return r
}
const root=([a,b])=>[rootFloor(a*S),rootFloor(b*S)+1n]
const absMax=([a,b])=>greatest([-a,b])
const sq=x=>times(x,x)
const proj=([x,y],[u,v])=>plus(times(x,u),times(y,v))
const det=([x,y],[u,v])=>minus(times(x,v),times(y,u))
const norm=z=>root(proj(z,z))
const average=z=>[0,1].map(i=>times(Q(1n,3n),sum(z.map(v=>v[i]))))
const delta=(u,v)=>u.map((x,i)=>minus(x,v[i]))

function trig(t) {
  // Both polynomials have Taylor order 33. The Lagrange remainder
  // is ≤ (1/100)^34 / 34!, so (1/100)^34 suffices.
  assert(absMax(t)*100n<S)
  let sin=zero, cos=Q(1n), term=Q(1n)
  for(let j=1n;j<=33n;j++){
    term=times(times(term,t),Q(1n,j))
    const op=(j%4n)<2n ? plus : minus
    if(j%2n) sin=op(sin,term)
    else cos=op(cos,term)
  }
  const err=ceil(S,100n**34n)
  return [sin,cos].map(x=>plus(x,[-err,err]))
}

function next(z) {
  const k=[999n,1000n,1001n].map(x=>Q(x,1000n))
  const v=z.map((r,i)=>{
    const f=times(Q(1n,10n),minus(k[i],proj(r,r)))
    return r.map((a,d)=>{
      const coupled=sum(z.filter((_,j)=>i!==j).map(b=>minus(b[d],a)))
      return plus(plus(a,times(f,a)),times(Q(1n,60n),coupled))
    })
  })
  const radii=v.map(norm)
  for(const [lo] of radii) assert(100n*lo>87n*S)
  return v.map(([x,y],i)=>{
    // sin(3θ) = 3 sin θ − 4 sin³ θ with θ = arg v_j − arg v_i.
    const sines=v.map((b,j)=>{
      if(j===i) return zero
      const s=ratio(det(v[i],b),times(radii[i],radii[j]))
      return times(s,minus(Q(3n),times(Q(4n),sq(s))))
    })
    const [s,c]=trig(times(Q(1n,300n),sum(sines)))
    return [minus(times(c,x),times(s,y)),plus(times(s,x),times(c,y))]
  })
}

export function entryCheck(denominator=0n) {
  // Include the closed box of +/- 1/denominator on every real coordinate.
  // The default is the exact original seed.
  assert(denominator>=0n)
  const h=denominator ? ceil(S,denominator) : 0n
  const initial=[[1n,1n],[1n,1n],[1n,-2n]].map(z=>z.map(x=>plus(Q(x),[-h,h])))
  const orbit=[initial]
  for(let n=1;n<=41;n++) orbit.push(next(orbit[n-1]))
  const [m0,m1,m2]=orbit.slice(0,3).map(average)
  const turn=det(delta(m1,m0),delta(m2,m1))
  assert(turn[0]*1000n>11n*S)

  // tan(π/12) = 2 − √3.  0.2679 < 2 − √3 < 0.28 by squaring.
  assert(17321n**2n>3n*10000n**2n && 172n**2n<3n*100n**2n)
  // Necessary condition for inclusion is B·C > 0 with a small tangent.
  // A strict failed test on this pair suffices at every earlier update.
  for(const [,B,C] of orbit.slice(0,41)){
    const dotHi=proj(B,C)[1]
    assert(-100n*det(B,C)[1]>28n*greatest([0n,dotHi]))
  }
  const after=orbit[41]
  for(const v of after){
    const [lo,hi]=proj(v,v)
    assert(v[0][0]>0n && 100n*lo>81n*S && 100n*hi<121n*S)
  }
  for(const [i,j] of [[0,1],[1,2],[2,0]]){
    const product=proj(after[i],after[j])
    assert(product[0]>0n && 10000n*absMax(det(after[i],after[j]))<2679n*product[0])
  }
  // Every real part is positive, hence all principal angles belong to one
  // ordinary half-plane lift. The three pair bounds imply total width < π/12.
  return {orbit,S,turn}
}
