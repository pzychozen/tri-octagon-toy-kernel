import {trials,D,wrap} from './trials.mjs'
import {audit,centerMap} from './guard.mjs'
import {rotate} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const {PI,abs,hypot,log}=Math
const out=[],rare={},rootExamples=[]
function row(mode,left,right){
  const result={mode,left,right,n:0,rightAction:0,alarm:0,missed:0,wrongRepair:0,maxAbsEstimate:0}
  out.push(result);return result
}
function test(r,T,word,now,m,p,n,bank){
 const a=audit(now,T,word,{mode:r.mode})
 r.n++
 if(a.delta===null)r.alarm++
 else {
  const err=abs(wrap(now-(a.state==='repair'?a.delta:0)-m))
  r.maxAbsEstimate=Math.max(r.maxAbsEstimate,err)
  if(err<1e-9)r.rightAction++
  else if(a.state==='repair'){
   r.wrongRepair++
   const id=r.mode+r.left
   rare[id]??={bank,n,T,word,now,m,p,a}
  }else r.missed++
 }
}
// Scan for a false orientation accepted as a valid writer by solving
// the one-dimensional angular calibration equation, holding both the
// received width and earned norm ratio fixed.
function collision(T,m,msg,bank,n){
 const r=hypot(...T[0])**2
 const rotateBy=p=>T.map(v=>rotate(v,p))
 const F=p=>{
  const map=centerMap(m+p/2,msg.j,rotateBy(p))
  return map?log(hypot(...map[0])**2/r):NaN
 }
 for(const dir of [1,-1]){
   let a=dir*D*1e-3,v=F(a)
   for(let i=1;i<=159;i++){
    let b=dir*i*D,w=F(b)
    if(v*w<=0){
     let l=a,h=b
     for(let t=0;t<50;t++){
       const mid=(l+h)/2
       if(v*F(mid)<=0)h=mid
       else l=mid
     }
     const q=(l+h)/2
     const ans=audit(m,rotateBy(q),msg,{mode:'center'})
     if(ans.state==='repair'&&abs(ans.delta)>1e-5){
       return {bank,n,old:T,damaged:rotateBy(q),angleDeg:q/D,m,msg,ans,residual:F(q)}
     }
    }
    a=b;v=w
   }
 }
 return null
}
const cases=[...trials(false),...trials(true)].map((x,i)=>({...x,bank:i<438?'original':'fresh',C:centerMap(x.m,x.message.j,x.T)}))
for(const mode of ['default','center']){
 for(const e of [1e-6,1e-5,.0001,.001,.01,.1,.5,1,2,5,10,20,30,45,60,90,120,150,180]){
   const m0=row(mode,'map',e),m1=row(mode,'map+slip',e)
   for(const {m,C,T,fault,n,bank,message:msg} of cases)for(const d of [1,-1]){
     const p=e*D*d,broken=(mode==='center'?C:T).map(x=>rotate(x,p))
     test(m0,broken,msg,m,m,p,n,bank)
     test(m1,broken,msg,m+fault,m,p,n,bank)
   }
 }
}
for(const t of [.001,.01,.1,1,5,10,20,40,50,60,70,79,80,80.01,89,90,91,99.99,100,110,120,140,160,179,180]){
  const row1=row('center','outer',t),inv=row('center','outer+invert',t)
  for(const {m,C,n,bank,message:msg} of cases)for(const d of [1,-1]){
    test(row1,C,msg,m+d*D*t,m,t,n,bank)
    test(inv,C,{...msg,tag:-msg.tag},m+d*D*t,m,t,n,bank)
  }
}
for(const {m,C,n,bank,message} of cases){
 const ex=collision(C,m,message,bank,n)
 if(ex)rootExamples.push(ex)
}
rootExamples.sort((a,b)=>abs(a.angleDeg)-abs(b.angleDeg))
writeFileSync('sensitivity.json',JSON.stringify({n:cases.length,out,rare,constructedCount:rootExamples.length,smallestFound:rootExamples.slice(0,3)},null,2)+'\n')
console.log(out.filter(r=>r.left==='map'&&r.mode==='center').map(r=>[r.right,r.alarm,r.wrongRepair,r.missed]))
console.log(rootExamples.length,rootExamples[0]?.angleDeg)
assert(out.filter(r=>r.left==='outer+invert'&&r.right<=80).every(r=>r.alarm===1704))
