// Two interleaved demands with one favorite and possibly different rare openings.
// Reuse the NGI 13 relay's exact impulse listener below. New teachers drawn from its fixed bank.
import assert from 'node:assert/strict'
import {P,free,list,bank,prep,states,copy,codes,write,read,gaps,drift,hold,rng,emit,csv} from './cells.mjs'
import {read as archive,label,order,avg,ci,shuffle} from '../NGI_13_20261226/common.mjs'
import {tape,planes} from '../NGI_13_20261226/stream/wire.mjs'
import {target} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {link} from '../NGI_07_20261225/gate/spring.mjs'
const {abs}=Math
// Compute proximity tracks of isolated impulses prior to evaluating the streams.
const paths=states[0].map(s=>[-1,1].map(y=>{
 const a=P.copy(s);P.transform(a,'scale',.01*y)
 return list(12,()=>{const g=P.gate(a.h);free(a,'Z');return g})
}))
const parityGap=Math.max(...[0,1].flatMap(i=>paths[i].flatMap((v,j)=>v.map((x,k)=>abs(x-paths[i+2][j][k])))))
assert(parityGap<1e-13)
// The spring sees the old sender position. Its approximately four-cycle free trace
// has only two distinguishable proximity classes. Use no impulse sign to find the class.
function listen(H,V,Z,guess,history){
 let bits=0
 for(let j=0;j<12;j++){
   const v=V[j+1]-.8*V[j]-.05*Z[j+1]+.3*(H[j]-target)
   if(abs(v+.1*(H[j]-target))<abs(v))bits|=1<<j
 }
 if(!bits)return {answer:guess,bits}
 let guess0=guess,guess1=guess
 for(let c=0;c<2;c++){
   let low=0,high=0,x=H[0],y=x,v=V[0],u=v
   const [lo,hi]=paths[c]
   for(let j=0;j<12;j++){
    const f=(bits>>j)&1
    v=.8*v+.05*Z[j+1]-(.30+.10*f*lo[j])*(x-target)
    u=.8*u+.05*Z[j+1]-(.30+.10*f*hi[j])*(y-target)
    x+=v;y+=u
    low+=(H[j+1]-x)**2+(V[j+1]-v)**2
    high+=(H[j+1]-y)**2+(V[j+1]-u)**2
   }
   history[c]+=Math.min(low,high)
   const a=low===high?guess:low<high?-1:1
   if(c===0)guess0=a;else guess1=a
 }
 return {answer:history[0]<=history[1]?guess0:guess1,bits}
}

const jump=process.argv.includes('--random-origin')
const K=1200,masks=[0,1,2].map(j=>planes(label(j).map(x=>-x))).concat([planes([0,0])])
const teachers=archive('teachers.csv').trim().split('\n').slice(1).map(l=>{
 const [h,fav,dir,p0,p1,p2,,,,,,...tail]=l.split(',').map(Number)
 return {h,fav,p:[p0,p1,p2],counts:tail.slice(0,3)}
})
// Bounded seven-tick error per run. Only registered counts enter the writer.
function minimum(t){
 const [i,j]=[0,1,2].sort((a,b)=>t[a]-t[b])
 return t[j]-t[i]>14?i:-1
}
for(const t of teachers)assert(t.p[minimum(t.counts)]===.05)
function simulate(f,input,policy,side){
 const sender=P.copy(states[0][input.ac]),b=f[3],scores=[0,0],g=gaps(f)
 const H=new Float64Array(13),V=new Float64Array(13),Z=new Float64Array(13)
 let t=0,right=0,gates=0,chosen=[],bits='',mask,err=0,invalid=0
 for(let i=0;i<K;i++){
  if(i%30===0){
   const k=side[i/30],j=policy(f,k)
   if(j==null)invalid++
   mask=masks[j??3];chosen.push(j??3)
   err=Math.max(err,drift(g,f))
  }
  const packet=input.packets[i]
  P.transform(sender,'scale',.01*packet.sign)
  for(let n=0;n<=12;n++){
    H[n]=b.h+1e-9*input.X[t];V[n]=b.v+1e-9*input.Y[t];Z[n]=b.z
    if(n===12)break
    // Switch the motion law at angle zero, shared by every schedule.
    const on=mask[(t+(jump?input.origin:0))%360]===packet.route
    gates+=+on
    link(sender,b,on,'spring')
    for(let j=0;j<7;j++)if(j!==3)free(f[j],'Z')
    t++
  }
  const y=listen(H,V,Z,packet.guess,scores).answer
  bits+=y===1?'1':'0';right+=+(y===packet.sign)
 }
 assert(f.every(s=>s.m===0));assert(drift(g,f)<1e-10&&err<1e-10)
 return {right,gates,chosen:chosen.join(''),bits,invalid,err}
}
const policies=['label',...bank,'one','swapped','uniform'],rows=[]
for(let batch=0;batch<32;batch++)for(const [a,b] of codes){
 const h=batch*9+3*a+b
 const fav=a===b?(a+1+batch%2)%3:3-a-b
 const get=(k,i)=>teachers.filter(t=>t.fav===fav&&t.p[k]===.05)[i%32]
 const trials=[get(a,batch),get(b,batch+13)]
 const lessons=trials.map(x=>minimum(x.counts))
 assert.deepEqual(lessons,[a,b])
 const u=rng(540815+h),side=shuffle(list(40,i=>i%2),u)
 const input=tape({h:4201+h,p0:.5,p1:.45},K)
 input.packets.forEach((p,i)=>p.route=order(trials[side[Math.floor(i/30)]].p,u()))
 let numerical
 for(const name of policies){
   const f=prep(771320+h),g=gaps(f)
   if(bank.includes(name))write(f,name,lessons)
   else if(name==='one'||name==='swapped')write(f,'counters',name==='one'?[0,a]:lessons)
   hold(f,4096)
   assert(drift(g,f)<1e-10)
   // Explicit labels stay with the numerical control only.
   const policy=name==='label'?((_,k)=>lessons[k]):name==='uniform'?(()=>3):
     name==='one'?(q=>read(q,'counters')[1]):name==='swapped'?((q,k)=>read(q,'counters')[1-k]):
     ((q,k)=>read(q,name)?.[k])
   const {right,gates,chosen,bits,invalid,err}=simulate(f,input,policy,side)
   if(name==='label')numerical={chosen,bits}
   const mismatches=[...bits].filter((x,i)=>x!==numerical.bits[i]).length
   if(bank.includes(name)){
     assert.equal(chosen,numerical.chosen);assert.equal(mismatches,0);assert.deepEqual(read(f,name),lessons)
   }
   rows.push({h,batch,a,b,fav,hA:trials[0].h,hB:trials[1].h,side:side.join(''),name,right,gates,chosen,mismatches,invalid,err})
 }
}
const summary=[]
for(const group of ['different','same'])for(const name of policies){
 const v=rows.filter(r=>(r.a===r.b)===(group==='same')&&r.name===name)
 const total=k=>v.reduce((s,r)=>s+r[k],0)
 const compare=key=>ci(list(32,t=>avg(v.filter(r=>r.batch===t).map(r=>(r.right-rows.find(s=>s.h===r.h&&s.name===key).right)/K))))
 const [lift,lo,hi]=compare('one')
 summary.push({group,name,n:v.length,correct:total('right'),trials:v.length*K,accuracy:total('right')/v.length/K,
  contact:total('gates')/(12*v.length*K),disagreements:total('mismatches'),invalid:total('invalid'),lift,lo,hi})
}
csv(jump?'random_runs':'contexts',rows);csv(jump?'random_origin':'scores',summary)
if(!jump)emit('scores.json',JSON.stringify(summary,null,2)+'\n')
console.table(summary.map(({group,name,correct,accuracy,lift})=>({group,name,correct,accuracy,lift})))
