// No rounding in this exponent shift. Assert all coordinates are exactly representable.
import assert from 'node:assert/strict'
const N=1n<<128n
function lift(x) {
  const a=BigInt(x*Number(N))
  assert.equal(Number(a)/Number(N),x)
  return a
}
const lo=(a,b)=>a<b?a:b, hi=(a,b)=>a>b?a:b
const pad=D=>(N+D-1n)/D
function floorRoot(n) {
  assert(n>=0n)
  let r=N
  if(n===0n)return 0n
  while(r*r>n)r=(r+n/r)/2n
  assert(r*r<=n&&(r+1n)**2n>n)
  return r
}
function neg([a,b]){return [-b,-a]}
function sub([a,b],[c,d]){return [a-d,b-c]}
function mul([a,b],[c,d]){
  const xs=[a*c,a*d,b*c,b*d]
  return [xs.reduce(lo),xs.reduce(hi)]
}
const wedge=([x,y],[u,v])=>sub(mul(x,v),mul(y,u))
const fixed=(x,rad)=>[lift(x)-rad,lift(x)+rad]
function unitImage(g,rad) {
  const x=lift(g),l=hi(-N,x-rad),h=lo(N,x+rad)
  assert(l<=h)
  const small=l<=0n&&h>=0n?0n:lo(l*l,h*h),large=hi(l*l,h*h)
  const y=[floorRoot(N*N-large),floorRoot(N*N-small)+1n]
  return [[[l,h],y],[[l,h],neg(y)]]
}
const add=(a,b)=>sub(a,neg(b))
const absInterval=([u,v])=>[u>0n?u:v<0n?-v:0n,hi(-u,v)]
const inner=([x,y],[u,v])=>add(mul(x,u),mul(y,v))
export {N,pad,lift,neg,sub,mul,wedge,fixed,unitImage,add,absInterval,inner}
