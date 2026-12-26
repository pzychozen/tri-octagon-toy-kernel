import {G,read,csv,json,rng,mean,se} from './common.mjs'
import {clock} from './timing.mjs'
import assert from 'node:assert/strict'
const {time,phase,update,physical,duty}=clock()
const {PI,cos,sin,hypot}=Math,TAU=2*PI
const windows=read('windows.csv').trim().split('\n').slice(1).map(line=>{
 const [k,outer,inner,offset,different,type,sameHeight,open,start,end,center,span]=line.split(',')
 return {k:+k,center:+center,span:+span}
})
const [A,B,C]=[54,180,0].map(k=>windows[k]),baseline=[0,0]
const optimum=w=>[.75*cos(w.center*G.rad),.75*sin(w.center*G.rad)]
// Only the grader can see the material pair, the mounting angle and this lookup.
const hit=(window,a)=>Math.abs(G.mod(a/G.rad-window.center+180)-180)<window.span/2
function train(seed,mount,start,target,mode,trace){
 const rand=rng(seed)
 let w=start
 for(let t=0;t<24;t++){
   const batch=[]
   for(let i=0;i<24;i++){
     // Rejection sampling is equivalent to uniform time arrivals.
     let x
     do{x=TAU*rand()}while(1.75*rand()>1+w[0]*cos(x)+w[1]*sin(x))
     const valid=hit(target,x+mount)
     const p=mode==='null'?.05+.90*target.span/360:(valid?.95:.05)
     batch.push([x,+(rand()<p)])
   }
   w=update(w,batch)
   if(trace){
    const [u,v]=physical(w,mount)
    trace.push({turn:trace.length+1,demand:target.k,u,v,openA:duty(A,[u,v]),openB:duty(B,[u,v]),hits:batch.reduce((s,a)=>s+a[1],0)})
   }
 }
 return w
}
const records=[],display=[],example=[]
const N=512
for(let h=0;h<N;h++){
 const seed=29751071+131071*h,u=rng(seed),m=TAU*u(),r=TAU*u()
 const trajectory=[]
 const first=train(seed+73229,m,baseline,A,'live',trajectory)
 const second=train(seed+82171,m,first,B,'live',trajectory)
 const no=train(seed+3451,m,baseline,A,'null')
 const zero=train(seed+4941,m,baseline,windows[1],'live')
 if(!h)example.push(...trajectory)
 for(const row of trajectory){
    if(!display[row.turn-1])display[row.turn-1]=[]
    display[row.turn-1].push(row)
 }
 const a=physical(first,m),b=physical(second,m)
 for(const [arm,target,w,counter] of [
  ['uniform',A,baseline,0],['learn',A,a,0],['randomPhase',A,physical(a,r),0],
  ['best',A,optimum(A),0],['nullTrain',A,physical(no,m),0],['unavailable',windows[1],physical(zero,m),0],
  ['switchFrozen',B,a,1],['switchLearn',B,b,1],['switchUniform',B,baseline,1],['switchBest',B,optimum(B),1]
 ]){
   const coin=rng(seed+15379+31*counter)
   const p=duty(target,w),total=windows.reduce((s,row)=>s+duty(row,w),0)
   assert(Math.abs(total-14.766416539353425)<1e-10)
   assert(hypot(...w)<.750000001)
   let ok=0,truth=0
   for(let i=0;i<128;i++){
     const t=coin(),x=phase(t,w),valid=hit(target,x)
     if(!i)assert(Math.abs(time(x,w)-t)<2e-11)
     truth+=valid;ok+=coin()<(valid?.95:.05)
   }
   assert(target.span===0||p<=duty(target,optimum(target))+1e-12)
   assert(Math.abs(duty(A,w)-duty(windows[18*4+7],w))<1e-12)
   records.push({arm,h,target:target.k,mount:m,u:w[0],v:w[1],strength:hypot(...w),duty:p,openA:duty(A,w),openB:duty(B,w),openC:duty(C,w),total,truth,ok})
 }
}
const take=arm=>records.filter(r=>r.arm===arm)
const stats=[...new Set(records.map(r=>r.arm))].map(arm=>{
 const a=take(arm),base=take(arm.startsWith('switch')?'switchUniform':'uniform')
 const dif=a.map((r,i)=>r.duty-base[i].duty),b=a.map((r,i)=>(r.ok-base[i].ok)/128)
 return {arm,N,gain:mean(dif),se:se(dif),wins:dif.filter(x=>x>0).length,average:mean(a.map(r=>r.duty)),A:mean(a.map(r=>r.openA)),B:mean(a.map(r=>r.openB)),C:mean(a.map(r=>r.openC)),successes:a.reduce((s,r)=>s+r.ok,0),freshGain:mean(b),freshSE:se(b)}
})
const trace=display.map((arr,i)=>({turn:i+1,...Object.fromEntries(['u','v','openA','openB','hits'].map(k=>[k,mean(arr.map(o=>o[k]))]))}))
// Verify each distinct target class under a separate 128-mount test, with no pooling.
const sweep=[]
for(const target of windows.filter(w=>w.span>0)){
 const d=[]
 for(let h=0;h<128;h++){
   const seed=8521987+65521*h+13107413*target.k
   const m=TAU*rng(seed)()
   const w=physical(train(seed+907,m,baseline,target,'live'),m)
   d.push(duty(target,w))
 }
 sweep.push({k:target.k,span:target.span,base:target.span/360,learned:mean(d),se:se(d),better:d.filter(x=>x>target.span/360).length})
}
csv('learning',records);csv('learning_summary',stats);csv('learning_trace',trace);csv('all_targets',sweep)
json('example',{example})
console.table(stats.map(({arm,average,wins,successes,A,B,C,se})=>({arm,average,wins,successes,A,B,C,se})))
console.log('improved targets',sweep.filter(r=>r.learned>r.base).length)
