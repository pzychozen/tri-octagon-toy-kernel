// NGI 24 • Blinded skip trials. Lower = inner, upper = outer for this experiment.
// No packets or remote fields are presented to the learner.
import {pair,mod,N,inspect,state} from '../../NGI_24_Influence/pilot/listen.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const data=process.argv[2],zero=()=>new Int8Array(N).fill(-1)
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i))
function coin(seed,D,b,t,arm){
 let x=(Math.imul(seed,0x9e3779b1)^Math.imul(t+1,0x85ebca6b)^Math.imul(D+19*b,0x31b6ce77)^Math.imul(arm+3,0x6c8e9cf5))>>>0
 x=Math.imul(x^(x>>>16),0x7feb352d);x=Math.imul(x^(x>>>15),0x846ca68b)
 return ((x^(x>>>16))>>>0)/4294967296
}
const seen=(B,t,d)=>d>=0&&B.pin[t]>=0&&(B.reach[t]&(1<<d))?d:-1
// Fixed stagger for each flight duration. Vary which parity is eligible.
// Each randomized inner action changes its outgoing launch only. No more trials
// until the current outcome. Upper skips use a separate draw at every opening.
function run(T,seed,D,b,drop,yoke=null,stop=N){
 const [L,U]=T,lo=zero(),heard=zero(),up=zero(),flag=zero(),post=zero(),turn=zero()
 const arrivals=[],arms=new Map()
 let p=1,q=1,next=b
 for(let t=0;t<N;t++){
   if(((t-b)&1)===0&&L.pin[t]>=0){
     const d=heard[t]=seen(L,t,up[t-D])
     if(d===L.pin[t])p=-p
     const k=mod(L.pin[t]-p)
     lo[t]=k
     if(t>=next&&t+2*D<stop){
       const a=+(coin(seed,D,b,t,yoke?2:1)<.5)
       // Stored at offer time before modifying the launch. Keys do not see a.
       const early=[k,L.pin[t],d,t%12,L.reach[t],D%2]
       arms.set(t,{a,k,early})
       if(!a)lo[t]=-1
       next=t+2*D+2
     }
   }
   if(((t-D-b)&1)===0){
     const skip=flag[t]=+(coin(seed,D,b,t,0)<drop)
     if(yoke){up[t]=yoke[t];continue}
     if(!skip&&U.pin[t]>=0){
       const flipped=+(lo[t-D]===U.pin[t])
       if(flipped)q*=-1
       turn[t]=flipped
       up[t]=mod(U.pin[t]-q)
     }
     post[t]=q
   }
 }
 for(const [s,{a,k,early}] of arms){
   const m=s+D,e=s+2*D,y=heard[e]+1
   // The update at e-2 precedes the earliest possible effect of this action.
   const late=[k,heard[e-2],lo[s-2]??-1,L.pin[e-2],L.reach[e-2],e%12]
   const x={seed,D,b,s,a,k,y,early,late}
   // Grader forks only the intermediate tick. The earlier inner action
   // can first affect the lower end at e. Earlier launches keep their states.
   if(!yoke){
     const before=turn[m]===1?-post[m]:post[m],j=U.pin[m]
     const ifOpen=act=>j<0?0:seen(L,e,mod(j-(act&&j===k?-before:before)))+1
     const send=ifOpen(1),omit=ifOpen(0)
     const skip=flag[m],open=a?send:omit
     assert.equal(y,skip?0:open)
     x.grader={skip,open,send,omit,flip:+(turn[m]===1),changed:+(!skip&&send!==omit),wouldChange:+(send!==omit),j}
   }
   arrivals.push(x)
 }
 return {arrivals,up,heard,lo,turn}
}
// Hierarchical frequency estimates of no contact / A / B / C.
// Pool coarser contexts as pseudocounts. Every datum is an actual choice.
const bins=new Map()
function keys(x,stage){
 const v=x[stage]
 return ['*',v.slice(0,1).join(),v.slice(0,3).join(),v.slice(0,5).join(),v.join()]
}
function fit(x){
 for(const stage of ['early','late'])for(const key of keys(x,stage)){
   const name=stage+'/'+x.a+'/'+key
   if(!bins.has(name))bins.set(name,[0,0,0,0])
   bins.get(name)[x.y]++
 }
}
function pred(x,stage,a){
 let p=[.25,.25,.25,.25]
 for(const k of keys(x,stage)){
   const n=bins.get(stage+'/'+a+'/'+k)
   if(n){
     const m=12+n[0]+n[1]+n[2]+n[3]
     p=p.map((v,i)=>(v*12+n[i])/m)
   }
 }
 return p
}

export {pair,mod,N,coin,run,fit,pred}
