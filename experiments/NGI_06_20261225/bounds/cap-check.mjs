// Two-sided audit for the 1e-9 primary-gain tolerance. Integer interval
// exclusions are independent of numerical witnesses. Witness generation can
// use binary64 because the test then treats each candidate as exact dyadics.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {N,pad,lift,neg,mul,add,absInterval,inner,wedge,fixed,unitImage} from './intervals.mjs'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const {bank}=JSON.parse(read('../../NGI_05_20261225/continuous/results/design.json'))
const measured=new Map(read('./measured.csv').trim().split(/\r?\n/).slice(1).map(l=>{
  const [i,c,...g]=l.split(',');return [i+':'+c,g.map(Number)]
}))
const [header,...rows]=read('./frontier.csv').trim().split(/\r?\n/).map(l=>l.split(','))
const guardSets={plain:[],later5:[2,3],all5:[0,1,2,3]}
const exact=x=>fixed(x,0n)
const sign=(x,s)=>s>0?x:neg(x)
// Enclose sin(π/36) and cos(π/36) with alternating Taylor bounds.
const c=fixed(.996194698092,pad(100_000_000_000n))
const sine=fixed(.087155742748,pad(100_000_000_000n))
const left=3141592653589n,right=left+1n,den=36_000_000_000_000n
function taylor(x,n,interval,lowerBound) {
  const factorial=k=>k?BigInt(k)*factorial(k-1):1n
  const denominator=factorial(n)*den**BigInt(n)
  let numerator=0n
  for(let k=n%2;k<=n;k+=2) {
    const mult=k%4<2?1n:-1n
    numerator+=mult*factorial(n)/factorial(k)*x**BigInt(k)*den**BigInt(n-k)
  }
  if(lowerBound)assert(interval[0]*denominator<=N*numerator)
  else assert(interval[1]*denominator>=N*numerator)
}
taylor(right,6,c,true);taylor(left,8,c,false)
taylor(left,7,sine,true);taylor(right,9,sine,false)
const turn=(w,side)=>{
  const s=sign(sine,side)
  return [inner([c,neg(s)],w),inner([s,c],w)]
}
const rawRadius=pad(100_000_000_000_000n)
const targetRadius=pad(1_000_000_000n)
const less=([a,b],[c,d])=>a*d<b*c

// Necessary constraints at the easiest endpoint of each interval.
// Positive r turns A*r + B > 0 into A_hi*r+B_hi>0.
function outer(X,Y,rays,a,b) {
  let low=[0n,1n],high=null
  for(const w of rays) {
    // The raw basis [X Y] is clockwise. Negate both numerators.
    const A=neg(mul(wedge(w,Y),a))[1], B=neg(mul(wedge(X,w),b))[1]
    if(A>0n&&less(low,[-B,A]))low=[-B,A]
    if(A<0n&&(!high||less([B,-A],high)))high=[B,-A]
    if(A===0n&&B<=0n)return null
  }
  return high&&!less(low,high)?null:{low,high}
}
// For a singular-value ratio at most H, a necessary quadratic inequality
// is P*r²-M*r+Q≤0. Use the best possible values across the interval boxes.
function possible(X,Y,I,d,s,H) {
  const P=H*inner(Y,Y)[0]*N*N, Q=H*inner(X,X)[0]*N*N
  const M=(H*H+1n)*mul(absInterval(wedge(X,Y)),s)[1]+2n*H*mul(inner(X,Y),d)[1]
  let v=[M,2n*P]
  if(less(v,I.low))v=I.low
  if(I.high&&less(I.high,v))v=I.high
  const [x,y]=v
  return P*x*x-M*x*y+Q*y*y<=0n
}
function build(axes,a,b,d,r,H) {
  const [X,Y]=axes
  const det=([x,y],[u,v])=>x*v-y*u
  const t=-Math.sqrt(1-d*d), v=(b-d*a)/t
  // At the exact supplementary κ=3 boundary, move a tiny distance
  // inside the cap. This uses part of the measured 1e−9 tolerance.
  if(H===3n&&d===.5&&r===1)d-=1e-10
  const z=-Math.sqrt(1-d*d)
  const cols=[[1,0],[0,1]].map(w=>{
    const i=det(w,Y)/det(X,Y)*r,j=det(X,w)/det(X,Y)
    return [a*i+(d*a+z*v)*j,-v*i+(z*a-d*v)*j]
  })
  return [0,1].map(k=>cols.map(col=>exact(col[k])))
}
// Sufficient check, with all original axes in boxes of radius 1e−14.
function witness(T,X,Y,a,b,rays,H) {
  const [f,g]=T,det=wedge(f,g)[0]
  assert(det>0n)
  if(H)assert(H*add(inner(f,f),inner(g,g))[1]<=(H*H+1n)*det)
  for(const w of rays)assert(inner(f,w)[0]>0n)
  for(const [w,target] of [[X,a],[Y,b]]) {
    const x=sign(inner(f,w),target),y=inner(g,w)
    assert(x[0]>0n)
    const sq=mul(x,x),norm=add(sq,mul(y,y))
    const gain=lift(Math.abs(target)),tol=N/1_000_000_000n
    assert(gain>tol&&norm[0]>0n)
    assert(sq[0]*N*N>=(gain-tol)**2n*norm[1])
    assert(sq[1]*N*N<=(gain+tol)**2n*norm[0])
  }
}
const summary={}
for(const row of rows){
  const z=Object.fromEntries(header.map((k,i)=>[k,row[i]]))
  const id=z.group+':'+z.code,j=+(z.edit==='Y')
  const goals=measured.get(id).map((x,i)=>i===j?-x:x)
  const axes=bank[z.group].axes
  const points=axes.map(w=>w.map(x=>fixed(x,rawRadius))),[X,Y]=points
  assert(wedge(X,Y)[1]<0n)
  const guarded=guardSets[z.guard]??[1-j,2,3]
  // Ray scales can differ because the inequalities are homogeneous.
  const rays=points.flatMap((w,k)=>{
    const p=w.map(x=>sign(x,goals[k]))
    return guarded.includes(k)?[turn(p,-1),turn(p,1)]:[p]
  })
  const [a,b]=goals
  const U=unitImage(a,targetRadius)[0],V=unitImage(b,targetRadius)
  const I=outer(X,Y,rays,U[0],V[0][0])
  assert.equal(!!I,!!+z.feasible)
  const s=summary[z.guard]??={requests:0,cap3:0,cap9:0,unrestricted:0}
  s.requests++
  if(!I)continue
  for(const H of [3n,9n,0n]){
    const alive=!H||V.some(q=>possible(X,Y,I,inner(U,q),absInterval(wedge(U,q)),H))
    assert.equal(alive,H?!!+z['any'+H]:true)
    if(!alive)continue
    const r=H?+z['r'+H]:+z.replay_r,d=H?+z['d'+H]:.5
    const T=build(axes,+z.a,+z.b,d,r,H)
    witness(T,X,Y,a,b,rays,H)
    s[H?'cap'+H:'unrestricted']++
  }
}
writeFileSync(new URL('./cap-check.json',import.meta.url),JSON.stringify(summary,null,2)+'\n')
console.log(JSON.stringify(summary,null,2))
