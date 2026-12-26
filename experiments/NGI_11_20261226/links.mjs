import {cycle,detect,buy} from './motion.mjs'
import {rng,save,csv,mean,se,sum} from './common.mjs'
import assert from 'node:assert/strict'
const names=['shared','synchronized','independent','opposite','lag','constant','negative','weak','zero','traffic','bias','detached']
const sizes=[16,48,128],M=512,T=32
const degree=t=>t===null?null:t*180/Math.PI
const high=x=>x?.95:.70
function prepared(h){
 const r=rng(31571567+2909*h)
 const draw=()=>Array.from({length:T+1},()=>r()<.5)
 const a=draw(),b=draw(),c=draw()
 const unique=r()>.2,correct=r()<.70,success=r()<.5,inspect=r(),coin=r()<.5?1:-1
 return {a,b,c,unique,correct,success,inspect,coin}
}
// Conditional independence of the two inspections given the schedule.
// "synchronized" has distinct names in the grader and the very same draws.
function sample(h,w,j,size,opt){
 const u=rng(31736134+1793*h+3175037*j+23458051*w),s=cycle()
 let misses=0
 for(let i=0;i<size;i++){
   const d=u()<.5?1:-1,unique=u()>=opt.tie,good=d*(u()<opt.adv?1:-1)
   const correct=u()<opt.q,coin=u()<.5?1:-1,both=u()<.5
   const c=unique?good*(correct?1:-1):opt.bias?opt.bias*d:coin
   const y=+(unique?c===good:both)
   s.take(d,c,y)
   misses+=unique&&!y
 }
 return [s.read(),misses]
}
function regime(name,p,w,j){
 let q=high(p.a[w]),adv=.95,tie=.2,bias=0
 if(name==='independent'&&j)q=high(p.b[w])
 if(name==='lag'&&j)q=high(w?p.a[w-1]:p.b[0])
 if(name==='opposite'&&j)q=high(!p.a[w])
 if(name==='constant')q=.95
 if(name==='negative')adv=.05
 if(name==='weak')adv=.55
 if(name==='zero')adv=.50
 if(name==='detached'&&w===T)q=j?.95:.70
 if(name==='traffic'){q=high(j?p.b[w]:p.a[w]);tie=p.c[w]?.10:.50}
 if(name==='bias'){q=.70;tie=.32;bias=p.c[w]?1:-1}
 return {q,adv,tie,bias}
}
const histories=[],stats=[],traces=[]
const policies=['fixed','skip','pool','raw','blind','informed']
const sign=y=>y?1:-1
for(const size of sizes){
 for(let h=0;h<M;h++){
   const p=prepared(h)
   let first,firstB
   for(const name of names){
     let calibrationErrors=0
     const observe=(w,j)=>{
       const [phi,miss]=sample(h,w,j,size,regime(name,p,w,j))
       calibrationErrors+=miss
       return phi
     }
     const a=[],b=[]
     for(let w=0;w<T;w++){a.push(observe(w,0));b.push(observe(w,1))}
     const match=detect(a,b)
     const latest=observe(T,0)
     // One positive update from x=0 gives xB=.125,nB=0, so the original
     // 95% policy requests a check. The target has no feedback until scoring.
     const stateB=Object.freeze({x:1/8,n:0}),D=sign(stateB.x>=0)
     const routeKnown=['shared','negative','weak','zero'].includes(name)
     const choices={fixed:true,skip:false,pool:buy(true,latest),raw:buy(match.loud,latest),
       blind:buy(match.share,latest),informed:buy(routeKnown,latest)}
     // Seal every decision before reading B's quality and generating its feedback.
     Object.freeze(choices)
     const qB=regime(name,p,T,1).q,qA=regime(name,p,T,0).q
     const good=p.unique?D*sign(p.correct):0
     const cue=p.unique?good*sign(p.inspect<qB):p.coin
     const row={size,name,h,score:match.score,rank:match.rank,usable:+match.qualified,rawLink:+match.loud,link:+match.share,latest:degree(latest),
       qA,qB,calibrationChecks:(2*T+1)*size,calibrationErrors}
     for(const k of policies){
       const ask=choices[k],route=ask?cue:D,miss=+(p.unique&&route!==good)
       row[k+'Paid']=+ask;row[k+'Error']=miss;row[k]=miss+.1*ask
     }
     assert.equal(stateB.x,.125)
     if(name==='shared'){first=JSON.stringify([a,b,latest,match,choices.blind]);firstB=JSON.stringify(b)}
     if(name==='synchronized')assert.equal(JSON.stringify([a,b,latest,match,choices.blind]),first)
     if(name==='detached')assert.equal(JSON.stringify(b),firstB)
     if(h<6&&size===128)traces.push({h,name,a:a.map(degree),b:b.map(degree),latest:degree(latest),...match,check:choices.blind})
     histories.push(row)
   }
 }
}
for(const size of sizes)for(const name of names){
 const v=histories.filter(r=>r.size===size&&r.name===name)
 const sample={size,name,histories:v.length,usable:sum(v,r=>r.usable),rawLink:sum(v,r=>r.rawLink),link:sum(v,r=>r.link),
   calibrationChecks:v[0].calibrationChecks,calibrationMeanErrors:mean(v,r=>r.calibrationErrors)}
 for(const k of policies){
   const diff=r=>r[k]-r.fixed
   sample[k+'Paid']=sum(v,r=>r[k+'Paid']);sample[k+'Error']=sum(v,r=>r[k+'Error'])
   sample[k+'Diff']=mean(v,diff);sample[k+'SE']=se(v,diff)
   // Known law of target yields a less noisy grading contrast conditional on action.
   sample[k+'Law']=mean(v,r=>r[k+'Paid']?0:.8*(r.qB-.70)-.10)
 }
 stats.push(sample)
}
csv('link_histories',histories);csv('link_summary',stats);save('link_examples',traces)
console.table(stats.filter(s=>s.size===128).map(({name,usable,rawLink,link,blindPaid,blindDiff,blindSE,blindLaw})=>({name,usable,rawLink,link,blindPaid,blindDiff,blindSE,blindLaw})))
