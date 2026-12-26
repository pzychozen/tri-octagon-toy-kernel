// NGI 24 • Blinded skip trials. Lower = inner, upper = outer for this experiment.
// No packets or remote fields are presented to the learner.
import {pair,mod,N,inspect,state} from './pilot/listen.mjs'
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
const method=['counts','early','late','pins']
const orientation=(k,d)=>k<0||d<0||k===d?0:mod(d-k)===1?1:-1
const summary=new Map(),perRun=[],examples=[],paths=[]
const top=p=>p.indexOf(Math.max(...p))
function evaluate(x,mode){
 if(mode==='pins'){
   // Both persistence and reversal of the last pre-sign are considered.
   const [k,lastHeard,lastTarget]=x.late
   return (2*x.a-1)*orientation(lastTarget,lastHeard)*orientation(k,x.y-1)
 }
 const stage=mode==='early'?'early':'late'
 const no=pred(x,stage,0),yes=pred(x,stage,1)
 const P=mode==='counts'?x.y?1-no[0]:no[0]:no[x.y]
 const Q=mode==='counts'?x.y?1-yes[0]:yes[0]:yes[x.y]
 const vote=.8*(Q-P)/(Q+P)
 // Under no causal response and a fair fresh local action, this factor
 // has conditional mean one. No unchosen observation is an input.
 return Math.log2(1+(2*x.a-1)*vote)
}
function gradeRun(trials,lag,drop,arm){
 const {seed,D,b}=trials[0]
 const sums=Object.fromEntries(method.map(k=>[k,{level:0,alarm:0,peak:0,plus:1,minus:1}]))
 const row={lag,drop,arm,seed,D,b,n:0,heard:0,skipped:0,upperRemoved:0,changed:0,flip:0,correct:0,noContact:0,high:0,miss:0,missSkip:0,missOther:0,missCaused:0,
 counts:0,early:0,late:0,pins:0,countsBits:0,earlyBits:0,lateBits:0,pinsBits:0,changedLetter:0,highLate:0,detectedEffect:0,opportunities:0}
 for(const x of trials){
   const forecast=pred(x,'early',x.a),guess=top(forecast)
   row.n++;row.heard+=+(x.y>0);row.correct+=+(guess===x.y);row.noContact+=+(x.y===0)
   for(const mode of method){
     const f=sums[mode]
     const v=evaluate(x,mode)
     if(mode==='pins'){
       f.plus*=1+.6*v;f.minus*=1-.6*v
       f.level=Math.log2((f.plus+f.minus)/2)
     }else f.level+=v
     f.peak=Math.max(f.peak,f.level)
     if(f.level>=Math.log2(20))f.alarm=1
   }
   if(drop===.25&&D===15)paths.push({seed,b,t:x.s,arm,letter:x.y,action:x.a,k:x.k,late:sums.late.level,pins:sums.pins.level})
   if(!x.grader)continue
   const g=x.grader
   row.skipped+=g.skip;row.upperRemoved+=+(g.skip&&g.open!==0)
   row.changed+=g.changed;row.flip+=g.flip
   row.changedLetter+=+(g.changed&&g.send>0&&g.omit>0)
   // A missing return is a question, never proof of an outer skip.
   const high=1-forecast[0]>=.75
   if(high){
     row.high++
     if(!x.y){
       row.miss++;row.missSkip+=g.skip;row.missOther+=1-g.skip;row.missCaused+=+(g.skip&&g.open!==0)
     }
   }
   if(lag==='fresh'&&drop===.25&&x.D===15&&high){
     const kind=!x.y?(g.skip&&g.open?'removed':!g.skip?'natural':'redundant'):g.changed?'response':'ordinary'
     if(!examples.some(e=>e.kind===kind))examples.push({kind,seed,D,b,t:x.s,k:x.k,a:x.a,y:x.y,forecast,grader:g})
   }
 }
 for(const mode of method){row[mode]=sums[mode].alarm;row[mode+'Bits']=sums[mode].level}
 row.highLate=+(sums.late.peak>=Math.log2(100))
 if(arm==='live'){
    row.detectedEffect=+(row.late&&row.changed>0)
    row.opportunities=+(row.changed>0)
 }
 perRun.push(row)
}
// A precommitted observer can decide whether to keep transmitting in
// the second half. An exclusive replay control hears the exact same returns.
const actions=new Map(),choices=[],budget=new Map()
let cut=2500
function precommit(history,D){
 const st=state()
 let certs=0,heard=0,active=false,log=0
 for(let t=0;t<cut;t++){
    const d=history.heard[t]
    if(d>=0)heard++
    const [at]=inspect(st,t,history.lo[t-2*D]??-1,d)
    if(at>=0)certs++
 }
 for(const x of history.arrivals){
    assert(x.s+2*D<cut)
    log+=evaluate(x,'late')
    if(log>=Math.log2(20))active=true
 }
 return {heard,certs,active}
}
function invest(T,seed,D,b){
 const L=run(T,seed,D,b,.25,null,cut)
 const Y=run(T,seed,D,b,.25,L.up,cut)
 const fixed=run(T,seed,D,b,.25,null,0)
 const x=precommit(L,D),y=precommit(Y,D)
 assert.deepEqual(L.heard,Y.heard)
 assert.equal(x.heard,y.heard)
 let launches=0,gain=0
 for(let s=cut;s<N;s++){
   if(L.lo[s]<0)continue
   launches++
   if(s+2*D<N&&L.turn[s+D]===1&&L.heard[s+2*D]>=0)gain++
 }
 for(const [i,pre] of [x,y].entries()){
   const lag=D===15?'fresh':'newDelay'
   const reward=i?0:gain
   const arm=i?'yoked':'live'
   choices.push({cut,seed,D,b,arm,heard:pre.heard,certs:pre.certs,active:+pre.active,launches,reward})
   // Both suffix actions have exact values. Remaining receive-only has no
   // outgoing launch cost and cannot create any new upper return effects.
   for(const [policy,send] of Object.entries({always:true,traffic:pre.heard>0,certificate:pre.certs>0,probe:pre.active,swapped:(i?x:y).active})){
      const key=[cut,lag,arm,policy].join()
      if(!actions.has(key))actions.set(key,{cut,lag,arm,policy,runs:0,committed:0,launches:0,reward:0})
      const r=actions.get(key)
      r.runs++
      if(send){r.committed++;r.launches+=launches;r.reward+=reward}
   }
   // Price the entire episode including experiments, with an always-transmit
   // prefix control in addition to treatment-matched first halves.
   for(const [hist,testing] of [[i?Y:L,true],[fixed,false]]){
     const prior=testing?pre:precommit(hist,D)
     const rules={always:true,certificate:prior.certs>0,traffic:prior.heard>0,...(testing?{probe:prior.active}:{})}
     let a=0,g=0,c=0,h=0
     for(let s=0;s<N;s++)if(hist.lo[s]>=0){
       if(s<cut)a++;else c++
       if(!i&&hist.turn[s+D]===1&&hist.heard[s+2*D]>=0){
         if(s<cut)g++;else h++
       }
     }
     for(const [policy,send] of Object.entries(rules)){
       const key=[cut,lag,testing,policy].join()
       if(!budget.has(key))budget.set(key,{cut,lag,testing:+testing,policy,prefixLaunch:0,prefixGain:0,launches:0,reward:0})
       const z=budget.get(key)
       z.prefixLaunch+=a;z.prefixGain+=g;z.launches+=a+(send?c:0);z.reward+=g+(send?h:0)
     }
   }
 }
}
let train=0
for(let seed=15100;seed<15228;seed++){
 const T=pair(seed,data)
 for(const D of [15,16,17])for(const b of [0,1])for(const x of run(T,seed,D,b,0).arrivals){fit(x);train++}
}
for(let seed=55100;seed<55228;seed++){
 const T=pair(seed,data)
 for(const D of [15,18,19,20])for(const b of [0,1])for(const drop of [0,.25]){
   if(drop===.25)for(cut of [2500,1000])invest(T,seed,D,b)
   const live=run(T,seed,D,b,drop),control=run(T,seed,D,b,drop,live.up)
   // An exact negative control. Every arrival is preserved, while local actions
   // are randomized afresh and have no causal path into the recorded upper tape.
   assert.deepEqual(live.heard,control.heard)
   assert.equal(live.arrivals.length,control.arrivals.length)
   for(let i=0;i<live.arrivals.length;i++){
      const a=live.arrivals[i],c=control.arrivals[i]
      assert.equal(a.s,c.s);assert.equal(a.y,c.y);assert.deepEqual(a.early,c.early);assert.deepEqual(a.late,c.late)
   }
   const lag=D===15?'fresh':'newDelay'
   for(const [arm,runData] of [['live',live],['yoked',control]]){
     if(runData.arrivals.length)gradeRun(runData.arrivals,lag,drop,arm)
     else perRun.push(Object.fromEntries(Object.keys(perRun[0]).map(k=>[k,({seed,D,b,lag,drop,arm})[k]??0])))
   }
 }
}
for(const r of perRun){
 const {lag,drop,arm}=r,key=[lag,drop,arm].join()
 if(!summary.has(key))summary.set(key,{lag,drop,arm,runs:0,active:0})
 const z=summary.get(key)
 z.runs++;z.active+=+(r.n>0)
 for(const k of Object.keys(r).slice(6))z[k]=(z[k]||0)+r[k]
}
function save(f,s){
 const path=new URL(f,import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(path,s)
 else assert(readFileSync(path,'utf8').replaceAll('\r','')===s,f)
}
function csv(name,rows){save(name,[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n')}
csv('budget.csv',[...budget.values()]);csv('invest.csv',[...actions.values()]);csv('invest-seeds.csv',choices)
csv('probe-seeds.csv',perRun);csv('probe.csv',[...summary.values()])
const controls=paths.filter(x=>x.arm==='yoked'),pairedPaths=paths.filter(x=>x.arm==='live').map((r,i)=>[r,controls[i]])
const picks=[]
for(let seed=55100;seed<55228;seed++)for(const b of [0,1]){
 const seq=pairedPaths.filter(([x])=>x.seed===seed&&x.b===b)
 if(seq.length){
  const live=seq.some(([x])=>x.late>=Math.log2(20)),yoked=seq.some(([,x])=>x.late>=Math.log2(20))
  for(const [a,c] of seq)assert(a.t===c.t&&a.letter===c.letter&&a.seed===c.seed)
  const kind=yoked?'false alarm':live?'detected':'undecided'
  if(!picks.some(v=>v.kind===kind))picks.push({seed,b,kind,trace:seq.map(([a,c])=>[a.t,a.letter,a.a,c.a,a.late,c.late])})
 }
}
save('paths.json',JSON.stringify(picks)+'\n')
save('examples.json',JSON.stringify(examples,null,2)+'\n')
console.log('Training probes',train,'validation schedules',perRun.length)
