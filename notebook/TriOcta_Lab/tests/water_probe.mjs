import assert from 'node:assert/strict'
import {probe} from '../web/water.js'
import {lift,estimate} from '../web/sheets.js'
const close=(a,b,e=2e-13)=>assert(Math.abs(a-b)<e,[a,b])
const tau=2*Math.PI
assert.equal(probe(null),null)
assert.equal(probe([1,null,2]),null)
close(probe([0,0,0]).center,1)
close(probe([0,tau/3,-tau/3]).A,1)
close(probe([0,-tau/3,tau/3]).B,1)
close(estimate([0,0,0],6),1)
let neutral=0
for(let j=0;j<6000;j++){
  const p=[j*.023%tau,j*.082%tau,j*.121%tau]
  const a=probe(p)
  const v=p.map(x=>x+tau/6)
  const b=probe(v)
  const c=probe([p[0],p[2],p[1]])
  close(a.d6,lift(p,.244,4))
  close(lift(p,1,0),-lift(v,1,0))
  close(lift(p,1,4),lift(v,1,4))
  close(a.center+a.A+a.B,1)
  close(a.S,b.S);close(a.A,b.A);close(a.A,c.B);close(a.B,c.A)
  close(a.S,Math.hypot(lift(p,.244,0),lift(p,.244+Math.PI/6,0)))
  for(const n of [8,12,24])close(estimate(p,n),0)
  if(a.P===0){
    neutral++
    assert(a.S>.901 && Math.max(a.A,a.B)>.97762304130656)
    assert.equal(a.A>a.B,Math.sin(p[1]-p[0])+Math.sin(p[2]-p[1])+Math.sin(p[0]-p[2])>0)
  }
  const w=[1e307,3e306,4e306],d=probe(p,w)
  close(d.A+d.B+d.center,1)
}
assert(neutral>0)
console.log('6,000 phase checks passed, including',neutral,'neutral triplets')
