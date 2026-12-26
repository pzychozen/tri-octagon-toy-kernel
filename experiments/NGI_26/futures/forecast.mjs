// One randomly chosen history per observation. Every learned target is local.
// True productive reversals and the other branch are available only in evaluation.
import {scene,pair,episode,full,N,coin,hit,blank,mod} from '../../NGI_25_Doubt/pilot/decide.mjs'
import {save} from './ensemble.mjs'
import assert from 'node:assert/strict'

const arms=['flip','nonflip','random','latest'],models=['inner',...arms]
const a4=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const table=()=>new Map()
const fits=Object.fromEntries(models.map(m=>[m,table()]))
const all=()=>[0,0,0,0,0,0]
const state=(p,hit,eligible,flips,word,aim,phase,when,action,letter)=>{
  const rate=hit===0?0:hit<4?1:hit<16?2:3
  const gap=eligible<9?0:eligible<32?1:2
  const ctx=[rate,gap,+(word===0),action,p,aim,when,phase,letter,Math.min(flips,3)]
  return [0,...ctx.map((_,j)=>ctx.slice(0,j+1).join('/'))]
}
function learn(model,keys,observed){
 for(const k of keys){
    if(!fits[model].has(k))fits[model].set(k,all())
    const row=fits[model].get(k)
    row[observed.route]++;row[4]+=observed.flip;row[5]++
 }
}
function predict(model,keys){
 let p=[.25,.25,.25,.25,.5]
 for(const k of keys){
    const row=fits[model].get(k)
    if(!row)break
    const prior=k===0?4:32
    p=p.map((v,i)=>(v*prior+row[i])/(prior+row[5]))
 }
 return p
}
// P(A), P(B), P(C) and P(local flip) versus the same three route degrees of
// freedom encoded as total mass, signed 120-degree vector and flip probability.
const rt=Math.sqrt(3)
let checks=0,error=0
function write(p){
 const [none,a,b,c,f]=p
 const scalar=[a,b,c,f],angular=[a+b+c,a-(b+c)/2,rt*(b-c)/2,f]
 const [m,x,y,w]=angular
 const geometry=[1-m,(m+2*x)/3,(m-x+rt*y)/3,(m-x-rt*y)/3,w]
 const direct=[1-scalar[0]-scalar[1]-scalar[2],...scalar]
 for(let i=0;i<5;i++)error=Math.max(error,Math.abs(geometry[i]-direct[i]),Math.abs(geometry[i]-p[i]))
 checks++
 assert(error<1e-12)
 return Object.freeze(geometry)
}
// Observe only the lower pin, received letter, current local time and choice.
// The digital word is the NGI 25 three-bit intersection with a 20-slot archive.
function local(action,id,regime){
 let latest=-1e6,paid=-1e6,p=1,word=7,history=0,offer=-1,inner=null,route=0,flip=0
 let n=0,on=0,turns=0,matched=0
 let a=null,b=null,random=null,best=2,last=null
 const updates=[]
 function observe(t,j,d){
   const heard=d>=0,reverse=heard&&d===j
   if(reverse)p=-p
   if(heard){word&=history>>>17;latest=t}
   history=((history<<1)|+(j>=0))&0xfffff
   const aim=j<0?-1:mod(j-p)
   const ordinary=j>=0&&t-latest<=24
   if(offer<0){
      const quiet=j>=0&&!ordinary&&t-paid>=48
      if(quiet&&(regime==='post'?!word:t>=192)){
         offer=t
         inner=[0,1].map(z=>state(p,n,on,turns,word,aim,t%12,0,z,-1))
         n=on=turns=0
      }else{
         if(quiet)paid=t
         if(t%120<2)n=on=turns=0
         on+=+(j>=0);n+=+heard;turns+=+reverse
         return +(ordinary||quiet)
      }
   }
   const age=t-offer
   if(age===0)return action
   if(age<=480){
     on+=+(j>=0);n+=+heard;turns+=+reverse
     if(heard){
       last={p,n,on,turns,word,aim,t,letter:d}
       if(reverse)a=last
       else b=last
       const priority=coin(id,0,0,t,241)
       if(priority<best){random=last;best=priority}
     }
     if(age%120===0){
       const row={age}
       if(a&&b){
         matched++
         for(const [key,v] of Object.entries({flip:a,nonflip:b,random,latest:last})){
           row[key]={tick:v.t,keys:state(v.p,v.n,v.on,v.turns,v.word,v.aim,v.t%12,age/120,action,v.letter)}
         }
       }
       updates.push(row)
       n=on=turns=0;a=b=random=last=null;best=2
     }
   }else if(age<=600){
      if(!route&&ordinary)route=1+aim
      if(reverse)flip=1
   }
   return +ordinary
 }
 return {observe,read:()=>({offer,inner,updates,matched,route,flip})}
}
function chosen(e,mode,donor,action,id,regime){
 const {L,Uexit,b,D,replyOnly,flags}=e
 const actor=local(action,id,regime)
 let q=1,p=1
 const sent=new Int8Array(N),out=blank(),heard=blank(),effect=new Uint8Array(N)
 if(!replyOnly)for(let u=0;u<D;u++)if(Uexit[u]>=0)out[u]=mod(Uexit[u]-1)
 for(let t=b;t<N;t+=2){
    const j=L.pin[t],d=heard[t]=t<D?-1:hit(L,t,out[t-D])
    if(d>=0&&d===j)p=-p
    const send=sent[t]=actor.observe(t,j,d)
    const u=t+D
    if(u>=N)continue
    if(!(flags[u]^mode)){q=donor.qpost[u];out[u]=donor.tape[u];continue}
    const dest=mod(j-p),active=Uexit[u],turn=send&&active===dest
    if(turn)q=-q
    if(active>=0&&(!replyOnly||send&&(e.upperReach[u]&(1<<dest))))out[u]=mod(active-q)
    if(turn&&u+D<N&&hit(L,u+D,out[u])>=0)effect[u+D]=1
 }
 const r=episode(e,mode,{kind:'plan'},donor,sent)
 assert.deepEqual(r.heard,heard)
 assert.equal(effect.reduce((a,b)=>a+b,0),r.log.effects)
 const o=actor.read()
 if(o.offer<0||o.offer+600>=N)return null
 assert.equal(o.updates.length,4)
 const productive=+effect.subarray(o.offer+481,o.offer+601).some(Boolean)
 return {o,heard,sent,launch:r.log.launch,productive,points100:100*r.log.effects-r.log.launch-2*action}
}
const rows=[],events=[],actions=[]
function updateFit(o,action){
 const observed={route:o.route,flip:o.flip}
 learn('inner',o.inner[action],observed)
 for(const u of o.updates)if(u.flip)for(const m of arms)learn(m,u[m].keys,observed)
}
function score(p,route,flip,productive){
 const seq=p.slice(0,4),i=seq.findIndex(z=>z>=Math.max(...seq)-1e-12)
 return {brier:seq.reduce((v,z,j)=>v+(z-+(j===route))**2,0),correct:+(i===route),
   flipLoss:(p[4]-flip)**2,remoteLoss:(p[4]-productive)**2}
}
function evaluate(o,action,productive,base,otherPoints,incLaunch){
 const estimates=o.inner.map(k=>write(predict('inner',k)))
 const inner=estimates[action],frozen=[...inner]
 const target={route:o.route,flip:o.flip,productive}
 const lift=estimates[1][4]-estimates[0][4]
 const r={...base,offer:o.offer,action,matched:o.matched,...target,innerFlip:inner[4],predictedLift:lift,choose:+(lift>.03),net100:otherPoints,incLaunch}
 actions.push(r)
 let current=Object.fromEntries(models.map(m=>[m,inner]))
 for(const u of o.updates){
    if(u.flip)for(const m of arms)current[m]=write(predict(m,u[m].keys))
    assert.deepEqual(inner,frozen)
    for(const m of models){
       const p=current[m],sc=score(p,o.route,o.flip,productive)
       const result={...base,offer:o.offer,action,matched:o.matched,age:u.age,model:m,write:+!!u[m],sample:u[m]?.tick??-1,
        ...target,pNone:p[0],pA:p[1],pB:p[2],pC:p[3],pFlip:p[4],...sc}
       events.push(result)
    }
 }
}
function batch(base,training,regime){
 let i=0,retained=0
 for(let seed=base;seed<base+128;seed++){
   const T=pair(seed,process.argv[2])
   for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
     const raw=scene(T,seed,D,b,calendar)
     for(const replyOnly of (regime==='post'?[false]:[false,true])){
       const e={...raw,replyOnly},donor=episode(e,2,full)
       for(const mode of [0,1]){
          const id=base*1000+i+++(regime==='post'?8000:0)
          const action=+(coin(id,0,0,0,112)<.5)
          const result=chosen(e,mode,donor,action,id,regime)
          if(!result)continue
          retained++
          const {o,productive,points100}=result
          if(training){
             updateFit(o,action)
             rows.push({id,seed,D,b,calendar,reply:+replyOnly,mode,offer:o.offer,action,matched:o.matched,route:o.route,flip:o.flip})
             continue
          }
          // Evaluation-only branch. Never passed to either predictor.
          const other=chosen(e,mode,donor,1-action,id,regime)
          assert.equal(other.o.offer,o.offer)
          assert.deepEqual(other.o.inner,o.inner)
          evaluate(o,action,productive,{id,seed,D,b,calendar,reply:+replyOnly,mode,regime},(2*action-1)*(points100-other.points100),(2*action-1)*(result.launch-other.launch))
       }
     }
   }
 }
 console.log('Retained histories',base,regime,retained)
}
batch(75100,true,'standard')
batch(95100,true,'standard')
for(const fit of Object.values(fits))for(const a of fit.values())Object.freeze(a)
batch(275100,false,'standard')
batch(275100,false,'post')
// A diagnostic replay after the fixed deadline. The inner forecast keeps
// its launch target. The outer clock rolls its 120-tick horizon forward.
function example(){
 const seed=115100,e=scene(pair(seed,process.argv[2]),seed,20,1,'free'),donor=episode(e,2,full)
 const rows=[]
 assert.equal(donor.tape[1273],0)
 for(const action of [0,1])for(const edit of [0,1]){
   const tape=donor.tape.slice()
   if(edit)tape[1273]=2
   const {o,heard,sent}=chosen(e,0,{...donor,tape},action,24,'post')
   assert.equal(o.offer,783)
   const inner=write(predict('inner',o.inner[action]))
   const sign=blank(),aim=blank()
   let p=1
   for(let t=1;t<N;t+=2){
      if(heard[t]>=0&&heard[t]===e.L.pin[t])p=-p
      sign[t]=p
      aim[t]=e.L.pin[t]===-1?-1:mod(e.L.pin[t]-p)
   }
   for(let t=1263;t<=1305;t+=2){
      let n=0,on=0,f=0,keys=null
      for(let r=t-118;r<=t;r+=2){
         const j=e.L.pin[r]
         on+=+(j>=0)
         if(heard[r]<0)continue
         n++;f+=+(heard[r]===j)
         keys=state(sign[r],n,on,f,0,aim[r],r%12,4,action,heard[r])
      }
      assert(f>0&&n>f)
      const now=write(predict('latest',keys))
      let first=0
      for(let r=t+2;r<=t+120;r+=2)if(sent[r]){first=1+aim[r];break}
      rows.push({action,edit,t,letter:heard[t],pole:sign[t],aim:aim[t],first,original:o.route,
       innerNone:inner[0],innerA:inner[1],innerB:inner[2],innerC:inner[3],
       none:now[0],a:now[1],b:now[2],c:now[3],pFlip:now[4]})
   }
 }
 for(const row of rows.filter(v=>v.edit)){
   const base=rows.find(v=>v.t===row.t&&v.action===row.action&&!v.edit)
   for(const k of ['innerNone','innerA','innerB','innerC'])assert.equal(row[k],base[k])
   if(row.t<1293)for(const k of ['a','b','c','none','pFlip'])assert.equal(row[k],base[k])
 }
 save('rolling.csv',rows)
}
example()
const summary=[],alloc=[]
for(const regime of ['standard','post']){
 const cs=actions.filter(v=>v.regime===regime)
 const picked=cs.filter(v=>v.choose)
 const sum=(rs,k)=>rs.reduce((a,b)=>a+b[k],0)
 const groups=new Map()
 for(const x of cs){
    if(!groups.has(x.incLaunch))groups.set(x.incLaunch,[])
    groups.get(x.incLaunch).push(x)
 }
 const costMatched100=[...groups.values()].reduce((a,ys)=>a+sum(ys,'choose')*sum(ys,'net100')/ys.length,0)
 alloc.push({regime,costMatched100,n:cs.length,send:picked.length,all100:sum(cs,'net100'),selected100:sum(picked,'net100'),
   uniform100:sum(cs,'net100')*picked.length/cs.length,recordedSends:sum(cs,'action'),eligible:cs.filter(v=>v.matched).length,
   updates:sum(cs,'matched'),route:cs.filter(v=>v.route).length,flip:sum(cs,'flip'),productive:sum(cs,'productive')})
 for(const age of [120,240,360,480])for(const model of models){
    const z=events.filter(v=>v.regime===regime&&v.age===age&&v.model===model)
    const item={regime,age,model,n:z.length,writes:sum(z,'write')}
    for(const k of ['brier','correct','flipLoss','remoteLoss','pFlip'])item[k]=sum(z,k)/z.length
    const starts=z.filter(r=>r.route>0)
    item.whenRouted=starts.filter(v=>[v.pA,v.pB,v.pC].findIndex(a=>a>=Math.max(v.pA,v.pB,v.pC)-1e-12)+1===v.route).length/starts.length
    item.selectedCorrect=starts.filter(v=>v.correct).length/starts.length
    summary.push(item)
 }
}
for(const [name,x] of [['train.csv.gz',rows],['forecasts.csv.gz',events],['choices.csv',actions],['accuracy.csv',summary],['allocation.csv',alloc]])save(name,x)
console.log('Angular writes',checks,'max component difference',error)
