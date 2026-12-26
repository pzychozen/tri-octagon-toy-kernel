// Participant. No road generator, grader, hidden time or future route access.
import {readFileSync} from 'node:fs'
const {abs,sign,min,max}=Math
export const orientation=x=>x < -1e-12 ? -1:1
export const cell=(x,n)=>{
 const u=abs(x)
 return min(2,n)*5 + (u<=.20+1e-12?0:u<=.32+1e-12?1:u<=.60+1e-12?2:u<=.80+1e-12?3:4)
}
export const empty=()=>Array.from({length:15},()=>[0,0,0,0])
export const value=([n,y,m,z])=>(z+2)/(m+4)-(y+2)/(n+4)
export function record(table,k,pay,y){
 const a=table[k], j=2*Number(pay)
 a[j]++; a[j+1]+=y
}
let fixed
export function learned(x,n){
 fixed??=JSON.parse(readFileSync(new URL('./training.json',import.meta.url))).high.cells
 return value(fixed[cell(x,n)])>.10
}
export function create(policy,budget,price,table){
 return {x:0,n:0,v:0,step:0,votes:0,tokens:budget==='fixed'?16:2,policy,budget,price,table,
 context:policy==='sensor'||policy==='sensorTrial',trial:['trial','sensorTrial','combined'].includes(policy),
 fit:['learned','combined','local','online','pooled','study'].includes(policy)}
}
// Public offer uses current address (state), sensor bit if paid for,
// and the optional independent random invitation. Advice arrives at the observer.
export function offer(s,flag=false,random=-1){
 const {x,n,step,policy:p,budget}=s
 if(budget==='refill' && s.v>0 && s.v%8===0)s.tokens=min(4,s.tokens+1)
 const freeze=flag&&s.context
 const dir=orientation(x)*(step>1?-1:1)
 const k=cell(x,n)
 let want=false
 if(!freeze){
   if(step)want=step===1
   else if(p==='frozen'||p==='habit')want=false
   else if(random>=0)want=random===1
   else if(s.fit)want=value(s.table[p==='pooled'?0:k])>s.price
   else want=abs(x)<=.32+1e-12 || (p!=='uncertain'&&n>=(p==='one'?1:2))
 }
 const pay=want&&(budget==='free'||s.tokens>0)
 if(pay&&budget!=='free')s.tokens--
 s.v++
 return {dir,k,freeze,pay,want}
}
export function act(o,advice,cue){
 if(o.pay!==(cue!==null))throw Error('unpaid or missing inspection')
 return o.pay?cue:o.dir*advice
}
// Exactly one bit of feedback. No label for the unused route.
export function update(s,o,b){
 if(o.freeze)return 'pause'
 if(s.policy==='frozen'&&s.v>32)return 'held'
 if(s.step){
   if(!o.pay&&s.step===1){s.step=0;return 'denied'}
   s.votes+=+(b===-orientation(s.x))
   if(s.step===1&&!s.votes){s.step=0;return 'cancel'}
   if(s.step++===4){
     const yes=s.votes>=3
     if(yes)s.x=-s.x
     s.step=s.votes=0
     return yes?'commit':'restore'
   }
   return 'test'
 }
 s.n=b*s.x<-.2-2e-12?s.n+1:0
 s.x=(7*s.x+b)/8
 if(s.n<4)return ''
 s.n=0
 if(!s.trial&&s.policy!=='flip')return 'four'
 const old=sign(s.x)*min(1,max(0,(1+abs(s.x))*(8/7)**4-1))
 s.x=s.trial?old:-old
 if(s.trial)s.step=1
 return s.trial?'park':'flip'
}
