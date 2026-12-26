// Requests are visible to the scheduler, and the local shell trajectory to
// the decoder. Only the environment sees the physical route. No outcome trains
// the switch. The impulse bank and parity reader follow NGI 13 relay.mjs.
import assert from 'node:assert/strict'
import {target} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {link} from '../../NGI_07_20261225/gate/spring.mjs'
import {P,free,rng,states,label,list} from '../../NGI_13_20261226/common.mjs'
import {tape,planes} from '../../NGI_13_20261226/stream/wire.mjs'
import {agree,check,enroll,undo} from './guard.mjs'
const {abs,floor}=Math
const paths=states[0].map(s=>[-1,1].map(y=>{
 const a=P.copy(s);P.transform(a,'scale',.01*y)
 return list(12,()=>{const g=P.gate(a.h);free(a,'Z');return g})
}))
const parityGap=Math.max(...[0,1].flatMap(i=>paths[i].flatMap((v,j)=>v.map((x,k)=>abs(x-paths[i+2][j][k])))))
assert(parityGap<1e-13)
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

export const K=1800
export const masks=[0,1,2,-1].map(k=>planes(k<0?[0,0]:label(k).map(x=>-x)))
export const worlds=['steady','change','bursts','rewire','alternate','glitch','neutral','unequal','q25clean','q25loud','q45clean','q45loud']
export const policies=['uniform','fixed','watch60','watch30','contact']
function traffic(row,input,kind){
 const {h,fav,dir}=row
 const rates=rng(7306319+h*879),bursts=rng(318337+h*7951),steps=rng(34223911+773*h)
 const early=60*(8+floor(5*steps())),late=60*(18+floor(5*steps()))
 const normal=[fav,(fav+dir+3)%3,(fav-dir+3)%3],reverse=[fav,normal[2],normal[1]]
 const glitches=rng(27069037+1249*h)
 let category=-1
 const packets=input.packets.map((p,n)=>{
   const u=rates(),persist=bursts()<.9
   if(kind!=='bursts'||!persist||n===0||n===early||n===late)category=u<.5?0:u<.95?1:2
   if(kind==='neutral')category=floor(3*u)
   if(kind.startsWith('q25'))category=u<.4?0:u<.75?1:2
   const switched=kind.startsWith('q45')?true:kind==='alternate'?floor(n/60)%2===1:
      ['change','bursts','rewire'].includes(kind)&&n>=early&&n<late
   const swap=switched||(kind==='glitch'&&glitches()<.02)
   const route=(swap?reverse:normal)[category]
   const request=kind==='rewire'||kind==='glitch'?normal[category]:route
   const noisy=(kind==='unequal'&&category!==2)||(kind==='q25loud'&&category!==2)||(kind==='q45loud'&&category===1)
   const sigma=noisy?1e-5:1e-9
   return {...p,switched,route,request,sigma}
 })
 return {early,late,packets}
}
// The gate starts at a fixed turn seam. Both motion choices run for complete
// turns only. On every tick the same seven occupied triads continue to evolve.
function governor(policy){
 let count=0,paused=false,mismatch=false,uniform=false
 const B=policy==='watch30'?30:60
 function action(k,n,request){
   if(n%B===0){
     uniform=policy==='uniform'||((policy.startsWith('watch')||policy==='contact')&&count>B/3)
     count=0
   }
   if(n%30===0)paused=uniform||mismatch
   count+=+(request===k)
   return paused
 }
 // Only the local residual-derived mask supplies feedback. A shared seam
 // and slot labels are explicit requirements of this additional controller.
 function inspect(k,n,request,bits,mask){
   if(policy!=='contact'||!bits)return
   let slot=-1
   for(let j=0;j<12;j++)if(bits>>j&1){
     const here=mask[(n*12+j)%360]
     if(here<0||(slot>=0&&slot!==here))return
     slot=here
   }
   if(slot===k||request===k)mismatch=slot!==request
 }
 return {action,inspect}
}
function run(fixture,input,world,policy,exemplar){
 const trial=structuredClone(fixture.s)
 const b=trial.pair[1],independent=[trial.pair[0],...trial.inner,...trial.extra]
 const source=P.copy(states[0][input.ac]),history=[0,0]
 const H=new Float64Array(13),V=new Float64Array(13),Z=new Float64Array(13)
 const {action,inspect}=governor(policy)
 const v={right:0,gates:0,gateErrors:0,paused:0,switched:0,falsePause:0,stale:0,changes:0,
   phaseGap:0,registerGap:0,gainGap:0,edgeGap:0,minMargin:180,checks:0,
   avoidRight:0,avoid:0,wrongOn:0}
 const trace=[],block=[],activity=[]
 let tick=0,previous=false
 for(let i=0;i<K;i++){
   const p=world.packets[i],k=agree(trial)
   if(k<0)throw Error('storage disagreement')
   const paused=action(k,i,p.request),mask=masks[paused?3:k]
   if(i&&paused!==previous)v.changes++
   previous=paused
   activity.push(paused)
   v.switched+=+p.switched
   v.falsePause+=+(paused&&!p.switched)
   v.stale+=+(!paused&&p.switched)
   v.paused+=+paused
   P.transform(source,'scale',p.sign*.01)
   let actual=0
   for(let j=0;j<=12;j++){
     H[j]=b.h+p.sigma*input.X[tick];V[j]=b.v+p.sigma*input.Y[tick];Z[j]=b.z
     if(j===12)break
     const enabled=mask[tick%360]===p.route
     v.gates+=+enabled
     actual|=enabled<<j
     link(source,b,enabled,'spring')
     for(let z=0;z<6;z++)free(independent[z],'Z')
     tick++
   }
   const {bits,answer}=listen(H,V,Z,p.guess,history)
   inspect(k,i,p.request,bits,mask)
   const correct=+(answer===p.sign)
   v.gateErrors+=+(bits!==actual)
   v.wrongOn+=+(bits!==0&&!actual)
   v.right+=correct
   v.avoid+=+(p.route===k)
   v.avoidRight+=+(p.route===k&&correct)
   if(exemplar)block.push([+(p.request===k),+(p.route===k),+paused,correct])
   if((i+1)%60===0){
     check(trial,fixture,v)
     if(exemplar){
       const count=t=>block.reduce((a,r)=>a+r[t],0)
       trace.push({block:(i+1)/60,flipped:+p.switched,reported:count(0),physical:count(1),paused:count(2),correct:count(3)})
       block.length=0
     }
   }
 }
 v.parity=+(history[0]!==history[1]&&+(history[1]<history[0])===input.ac%2)
 v.undoGap=undo(trial,fixture)
 const {early,late}=world
 const at=activity.indexOf(true,early),back=activity.indexOf(false,late)
 v.pauseLag=at<0||at>=late?-1:at-early
 v.resumeLag=back<0?-1:back-late
 assert.equal(source.m,0)
 return {v,trace}
}
export function history(row){
 const input=tape({...row,h:row.h+73599},K)
 const f=enroll(row),evidence=[],trace=[]
 for(const kind of worlds){
   const world=traffic(row,input,kind)
   for(const policy of policies){
     const r=run(f,input,world,policy,row.h===0)
     evidence.push({kind,policy,h:row.h,...r.v})
     for(const b of r.trace)trace.push({kind,policy,...b})
   }
 }
 return {header:{h:row.h,fixture:f.index,avoid:f.k,header:f.header,ticks:f.ticks},evidence,trace}
}
