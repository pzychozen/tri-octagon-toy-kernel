// Exploratory follow-up. Same compact angle as the handoff, one for each
// stream. Read alongside the block estimate and a running dot product.
import {rng,sum,csv,save} from './common.mjs'
import {detect,cycle} from './motion.mjs'
import assert from 'node:assert/strict'
const N=256,T=32,logs=[],summary=[]
const step=(angle,d,c,y)=>angle+(d*c/64)*(Math.cos(angle)-(2*y-1)*Math.sin(angle))
// Compare first differences using constant extra memory. It has no shift check.
function rolling(){
 let a0,b0,ab=0,aa=0,bb=0
 return (a,b)=>{
   if(a0!==undefined){
     const u=a-a0,v=b-b0
     ab+=u*v;aa+=u*u;bb+=v*v
   }
   a0=a;b0=b
   return aa&&bb?ab/Math.sqrt(aa*bb):0
 }
}
function sample(h,plan,name){
 const q=rng(890773+1079*h)
 const sequence=Array.from({length:T+1},()=>[q()<.5?.95:.70,q()<.5?.95:.70])
 const roll=rolling(),link=name==='shared'
 const a=[],b=[],p=[],z=[],t=[Math.PI/6,Math.PI/6]
 let checks=0,visits=0,errors=0,score=0
 for(let w=0;w<T;w++){
   for(const k of [0,1]){
     const u=rng(87329082+h*193+33469*w+2339731*k),s=cycle()
     for(let j=0;j<plan.sessions;j++){
       let x=0,n=0
       const count=plan.natural?128:plan.paid
       for(let i=0;i<count;i++){
         const a=u()<.5?1:-1,d=a*(x>=-1e-12?1:-1)
         const invite=n===0&&Math.abs(x)<=.20+1e-12||n>=2
         const pay=!plan.natural||invite
         const land=u(),unique=land>=.2,g=a*(u()<.95?1:-1)
         const current=plan.offset&&j*count+i>=count*plan.sessions/2?w+1:w
         const quality=sequence[current][link?0:k]
         const c=unique?g*(u()<quality?1:-1):u()<.5?1:-1
         const r=pay?c:d,y=+(unique?r===g:land<.1)
         if(pay){
           s.take(d,c,y);checks++
           t[k]=step(t[k],d,c,y)
         }
         if(plan.natural){
           const bit=a*r*(2*y-1)
           n=x*bit<-.2-2e-12?(n+1)%4:0
           x=(7*x+bit)/8
         }
         visits++;errors+=unique&&!y
       }
     }
     ;(k?b:a).push(t[k]);(k?z:p).push(s.read())
   }
   score=roll(t[0],t[1])
 }
 const raw=detect(a,b),pooled=detect(p,z)
 assert(Math.abs(raw.score-score)<1e-10)
 return {plan:plan.label,name,h,visits,checks,errors,score,small:+(score>.45),shifted:+raw.share,
   pooled:+pooled.share,eligible:+pooled.qualified}
}
for(const plan of [
 ...[16,48,128].map(paid=>({label:'paid'+paid,sessions:1,paid})),
 {label:'offset128',sessions:1,paid:128,offset:true},
 ...[1,4,16].map(sessions=>({label:'invited'+sessions,sessions,natural:true}))
])for(const name of ['shared','independent']){
 const rows=Array.from({length:N},(_,h)=>sample(h,plan,name))
 const stat={plan:plan.label,name,N}
 for(const key of ['visits','checks','errors','small','shifted','pooled','eligible'])stat[key]=sum(rows,r=>r[key])
 logs.push(...rows);summary.push(stat)
}
csv('sparse_histories',logs);csv('sparse',summary)
console.log(summary.map(s=>[s.plan,s.name,s.checks/s.N/T/2,s.small,s.shifted,s.pooled,s.eligible]))
