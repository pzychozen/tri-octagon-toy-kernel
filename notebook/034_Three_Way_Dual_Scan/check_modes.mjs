/* Read-only check against the existing Flow lab module. */
import assert from 'node:assert/strict'
import {spectrum, modeSeries} from '../TriOcta_Lab/web/flow-math.js'

const sample = [
  ['baseline', Math.PI, Math.E],
  ['B only', Math.PI, Math.E+.1],
  ['antisymmetric', Math.PI+.1, Math.E-.1],
]
for (const [label,A,B] of sample) {
  for (const [name,sign] of [['scan',1],['paper',-1]]) {
    const beta=sign*B/(A+1), theta=Math.acos(beta)/2
    const p={a:2*beta,rho:0,gamma:-1,x0:1,m0:0}
    const s=spectrum(p)
    assert.ok(Math.abs(p.a)<=1.5 && s.stability==='Unit boundary' && s.d===1)
    const u=Math.cos(theta),v=Math.sin(theta)
    const err=Math.max(...s.roots.map(([r,i])=>Math.hypot(r-(u*u-v*v),Math.abs(i)-2*u*v)))
    assert.ok(err<1e-14)
    const {x,m}=modeSeries(p)
    const drift=Math.max(...x.map((t,j)=>Math.abs(t*t+m[j]**2-2*beta*t*m[j]-1)))
    assert.ok(drift<1e-13)
    console.log(label,name, 'a',p.a,'angle°',s.angle*180/Math.PI,'root error',err,'quadratic error',drift)
  }
}
