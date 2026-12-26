// Exploratory transfer to the original Lab gate. No graph assumption.
import {frame} from '../../notebook/TriOcta_Lab/web/cube-math.js'
import {intervals,gate} from '../../notebook/TriOcta_Lab/web/inner-gate.js'
import {G,mesh,csv,rng,mean,se} from './common.mjs'
import {clock} from './timing.mjs'
import assert from 'node:assert/strict'
const {sin,cos,PI,hypot}=Math,T=2*PI,{update}=clock()
const F=frame({vertices:mesh.shell,faces:mesh.faces})
const summaries=[],records=[]
for(const s of [.78,.84,.90,.99]){
 const {coverage:q,easedCoverage:ease,entry}=intervals(s)
 function open(x){return q===1||q>0&&Math.abs(G.mod(x/G.rad,60)-30)<30-entry}
 for(let i=0;i<3600;i++){
   const t=(i+.3722)/10
   assert.equal(open(t*G.rad),gate(F,s,t).panels[0].count>0)
 }
 for(let h=0;h<512;h++){
   const seed=1234201+8191*h,u=rng(seed),m=T*u()
   const pilot=Array.from({length:192},()=>{
     const x=u()*T
     return [x,+(u()<(open(x+m)?.95:.05))]
   })
   const scores=Array.from({length:9},(_,i)=>{
    let a=0,b=0
    for(const [x,y] of pilot){a+=(y-.05)*cos((i+1)*x);b+=(y-.05)*sin((i+1)*x)}
    return hypot(a,b)
   })
   const chosen=scores.indexOf(Math.max(...scores))+1
   for(const [arm,k] of [['one',1],['six',6],['choose',chosen]]){
    let w=[0,0]
    const r=rng(seed+623)
    for(let j=0;j<16;j++){
      const batch=[]
      for(let n=0;n<24;n++){
        let x
        do{x=T*r()}while(1.75*r()>1+w[0]*cos(k*x)+w[1]*sin(k*x))
        batch.push([k*x,+(r()<(open(x+m)?.95:.05))])
      }
      w=update(w,batch)
    }
    // Six equal angular windows. Every competing mode from 1 to 9 integrates to zero.
    const center=PI-6*m
    const share=k===6&&q>0&&q<1?q+sin(PI*q)/PI*(w[0]*cos(center)+w[1]*sin(center)):q
    if(h<8){
      let e=0
      for(let i=0;i<18000;i++){
       const x=(i+.5)*T/18000
       if(open(x+m))e+=1+w[0]*cos(k*x)+w[1]*sin(k*x)
      }
      assert(Math.abs(e/18000-share)<.001)
    }
    records.push({s,arm,h,k,m,u:w[0],v:w[1],share})
   }
 }
 for(const arm of ['one','six','choose']){
  const rows=records.filter(r=>r.s===s&&r.arm===arm),a=rows.map(r=>r.share)
  summaries.push({s,arm,N:a.length,usedSix:rows.filter(r=>r.k===6).length,uniform:q,trained:mean(a),se:se(a),above:a.filter(v=>v>q+1e-10).length,best:q+.75*sin(PI*q)/PI,eased:ease})
 }
}
csv('six',records);csv('six_summary',summaries)
console.table(summaries)
