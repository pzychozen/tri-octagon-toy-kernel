// Independent fixtures for the desktop instruments. No network or native model.
import assert from 'node:assert/strict'
import {instruments} from '../web/atlas-desktop.js'
const [response,locks,periods] = instruments
function near(x,y,tolerance=2e-12) {
  assert.ok(Math.abs(x-y)<=tolerance, x+' differs from '+y)
}

for (const widget of instruments) {
  for (const {values} of widget.presets) {
    const output=widget.compute(Object.freeze({...values}))
    assert.equal(output.plots.length,2)
    assert.deepEqual(output,widget.compute(values))
    for (const {series} of output.plots) {
      for (const {x,y} of series) {
        assert.equal(x.length,y.length)
        assert.ok(x.every(Number.isFinite) && y.every(Number.isFinite))
      }
    }
  }
}

// Build the six-ring phase matrix from the two native linear stages,
// independently of the reduced characteristic coefficients. Integers keep
// detunings much smaller than double precision exact in this check.
const mul = (A,B) => A.map(row=>row.map((_,j)=>
  row.reduce((s,x,i)=>s+x*B[i][j],0n)))
const mat = f => [0,1,2].map(i=>[0,1,2].map(j=>f(i,j)))
const trace = A=>A[0][0]+A[1][1]+A[2][2]
function exactBlock(t,m) {
  // τ=t/1000, u=m/1000000. Gauge z=−1 flips only the seam.
  const base=1000n, radii=[base-t,base,base+t]
  const g=base**2n-t*t, gDen=4n*base**2n
  const ellDen=1000000n*base**4n, ell=ellDen+m*t**4n
  const abc=radii.reduce((s,x)=>s*x,1n), pDen=abc*gDen
  const seam=(i,j)=>Math.abs(i-j)===2 ? -1n : 1n
  const S=mat((i,j)=>i===j?ellDen-2n*ell:ell*seam(i,j))
  const P=mat((i,j)=>{
    const factor=g*(abc/radii[i])
    return i===j ? pDen-factor*(3n*base-radii[i]) : factor*radii[j]*seam(i,j)
  })
  const J=mul(S,P), den=ellDen*pDen
  const J2=mul(J,J), T=trace(J), B=(T*T-trace(J2))/2n
  const D=(trace(mul(J2,J))-T*trace(J2)+B*T)/3n
  const disc=T*T*B*B-4n*B**3n-4n*T**3n*D-27n*D*D+18n*T*B*D
  const scale=base**4n, unit=den*t**4n
  return {
    J,den,J2,disc,T:Number(T*scale)/Number(unit),
    B:Number(B*scale**2n)/Number(unit**2n),D:Number(D*scale**3n)/Number(unit**3n)
  }
}
for (const t of [1n,7n,31n,50n]) {
  const tau=Number(t)/1000
  const {threshold,atZeroMatrix}=response.compute({tau,u:0}).optional
  const left=BigInt(Math.floor(threshold*1e6))
  assert.ok(exactBlock(t,left).disc>0n && exactBlock(t,left+1n).disc<0n)
  if(t===1n) assert.equal(left,698365n)
  for (const m of [-1000000n,-1000n,0n,1000n,500000n,left,left+1n,1000000n]) {
    const u=Number(m)/1e6, exact=exactBlock(t,m)
    const {scaled:got,g,wells,eps,radii:r}=response.compute({tau,u}).optional
    assert.ok(wells.every(x=>x>0))
    r.forEach((x,i)=>near(eps*x*(wells[i]-x*x)+g*(3-3*x),0,2e-16))
    near(got.T,exact.T)
    near(got.B,exact.B)
    near(got.D,exact.D)
    assert.equal(Math.sign(got.disc),exact.disc<0n?-1:exact.disc>0n?1:0)
    got.real.forEach((x,i)=>{
      const y=got.imag[i]
      near(x**3-3*x*y*y-exact.T*(x*x-y*y)+exact.B*x-exact.D,0)
      near(3*x*x*y-y**3-2*exact.T*x*y+exact.B*y,0)
    })
    if (!m) {
      assert.ok(exact.J.flat().some(x=>x!==0n))
      assert.ok(exact.J2.flat().every(x=>x===0n))
      mat((i,j)=>near(Number(exact.J[i][j])/Number(exact.den),atZeroMatrix[i][j],1e-17))
    }
  }
}

// Independent decimal convolution from 97-place evaluations truncated at 64.
// π, e, φ, ζ(3)/(πeφ), in that order, retaining the integer digit.
const digits=[
  '31415926535897932384626433832795028841971693993751058209749445923',
  '27182818284590452353602874713526624977572470936999595749669676277',
  '16180339887498948482045868343656381177203091798057628621354486227',
  '00869947475170350024975236574826236636378643694576505386076137303'
]
const convolve=(a,b)=>{
  const c=Array(a.length+b.length-1).fill(0)
  a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y))
  return c
}
const factors=d=>digits.map(str=>Array.from(str.slice(0,d+1),Number))
const raw=d=>factors(d).reduce(convolve)
assert.deepEqual(raw(2).slice(2,4),[48,472])
assert.deepEqual(raw(3).slice(2,4),[48,508])
assert.equal(digits.map(s=>BigInt(s.slice(0,5))).reduce((a,b)=>a*b),12006509419262600n)
const profile=raw(64)
assert.deepEqual(profile.slice(0,7),[0,0,48,508,1704,3429,7953])
assert.ok(profile.every(Number.isSafeInteger))
const signs=profile.slice(2,63).map((x,i)=>
  Math.sign(profile[i+3]**2-x*profile[i+4]))
assert.equal(signs.filter(s=>s>0).length,43)
assert.equal(signs.filter(s=>s<0).length,18)
const moments=c=>{
  const m=p=>c.reduce((s,x,i)=>s+x*i**p*10**(-i),0)
  return [m(1)/m(0),m(2)/m(0)-(m(1)/m(0))**2]
}
moments(profile).forEach((v,j)=>near(v,factors(64).map(moments).reduce((s,m)=>s+m[j],0),1e-13))

// Verify both positive locks in the original rational function. There are
// no additional positive roots at the two thresholds themselves.
const trial=(lambda,carry=0,start='lock')=>locks.compute({lambda,start,carry,steps:40}).optional
for(let i=10;i<=1400;i++){
  const lambda=i/100
  const {kind,r,partner,X,Y,folded,defect}=trial(lambda)
  near(X[0],r)
  near(Y[0],partner)
  near(X[1],lambda<.5?partner:r)
  near(Y[1],lambda<.5?r:partner)
  near(X[2],r)
  near(folded,r*r+partner*partner)
  assert.equal(kind,i<50?'Two-cycle':i>250?'Fixed pair':'Hinge only')
  if (i>=50 && i<=250) assert.equal(r,1)
  assert.ok(defect<2e-12)
}
const phi=(1+Math.sqrt(5))/2
near(trial(12).folded,32+55*phi)
assert.deepEqual(trial(.4).X.slice(0,4),[2,.5,2,.5])
const balances=[]
for (let q=0;q<=50;q++) {
  const {carriedPair:{a,b},X,Y,defect}=trial(.4,q,'layers')
  near(a+b,.988)
  near(X[0]*Y[0],1)
  assert.ok(defect<2e-12)
  balances.push(Math.abs(a-b))
}
assert.equal(balances.indexOf(Math.min(...balances)),1)
assert.ok(Math.min(...balances)>0)

// Independent self-contact sine integral via Taylor moments of the two
// cubics, instead of the instrument's composite quadrature.
function exactGreen(j,theta,nu) {
  const h=j*Math.PI/32
  let term=h, sum=0
  for(let m=1;m<47;m+=2){
    const moment=(2**(m+4)-4)/((m+4)*(m+3)*(m+2)*(m+1))
    sum+=term*moment
    term*=-h*h/((m+1)*(m+2))
  }
  return (sum+Math.sin(j*theta)*(Math.sin(h/2)/(h/2))**4/2)/(j*nu)
}
const rx=(a,terms='8',lag=1)=>periods.compute({a,terms,lag}).optional
const ref=rx(.4)
near(ref.circuit*2,6.74125587006,5e-12)
near(ref.D,2.272816524833365,1e-13)
near(ref.Z[0],.40066460236,5e-12)
ref.S.forEach((s,i)=>near(s,exactGreen(2*i+1,ref.theta,ref.nu),2e-14))
const residuals=['1','2','4','8'].map(n=>Math.max(...rx(.4,n).residuals.map(Math.abs)))
assert.ok(residuals[0]>4e-4 && residuals.at(-1)<1e-14)
assert.ok(residuals.every((v,i)=>i===0||v<residuals[i-1]))
for(let i=1;i<=40;i++) {
  const a=i/100
  const {Z,Y,H,coeff,passes,signedDistance,stockDistance}=rx(a)
  near(signedDistance,2)
  near(stockDistance,0)
  assert.ok(passes<20)
  assert.ok(coeff.slice(1).reduce((s,c)=>s+Math.abs(c),0)<.05*a)
  assert.ok(H[0]>0)
  const n=Z.length/2
  near(Z[n/2],0)
  assert.ok(Y[n/2]<0 && Y[3*n/2]>0)
  for(let j=0;j<n;j++){
    near(Z[j],-Z[j+n])
    near(Y[j],-Y[j+n])
    near(H[j],H[j+n])
  }
}
near(rx(.4,'8',2).signedDistance,0)
assert.ok(rx(.4,'8',.5).stockDistance>1)
console.log('Desktop readings passed. Exact six-ring signs, SRG convolution, 1391 diagonal settings and 40 RX amplitudes.')
console.log('Prepared RX at a = 0.4', {D:ref.D,Z0:ref.Z[0],signedPeriod:2*ref.circuit,residuals})
