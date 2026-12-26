// Local 047 observer. No trajectory changes, no prior payload or departure in listen().
import {read,simulate,az,dist} from '../../NGI_18_Encounter/observer.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const dir=process.argv[2], L=15, ALL=(1<<L)-1
const mod=x=>(x%L+L)%L
const uniform=s=>()=>((s=(Math.imul(s,1664525)+1013904223)>>>0)/2**32)
const singleton=m=>m!==0&&!(m&(m-1))
const sum=(a,k)=>a.reduce((v,x)=>v+x[k],0)
const arms=['clean','unique','nearest','mask25','mask50','invert01','invert05','invert10','stale','buffered']
function report(file,rows){
 const columns=Object.keys(rows[0]),csv=[columns,...rows.map(r=>columns.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 const uri=new URL(file+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(uri,csv)
 else assert.equal(readFileSync(uri,'utf8').replaceAll('\r',''),csv)
}
// Pin codes 1,2,3. A missing transition is null. The call itself signals a contact.
function listen(angle,transition){
 const nearest=((Math.floor((angle-30+1e-10)/120)%3)+3)%3
 const alternatives=[0,1,2].filter(k=>k!==nearest&&dist(angle,az(k))<=82+1e-9)
 if(!alternatives.length)return nearest+1
 assert.equal(alternatives.length,1)
 return transition===null?0:(transition?nearest:alternatives[0])+1
}
function measured(arm,bit,stale,u){
 if(arm==='nearest')return true
 if(arm==='unique'||arm==='mask25'&&u<.25||arm==='mask50'&&u<.5)return null
 if(arm==='stale')return stale
 if(arm.startsWith('invert')&&u<Number(arm.slice(6))/100)return !bit
 return bit
}
// Forecast[t] is the outer clock's own prediction due on tick t.
// Any report must fit a single 15-tick slice, even when it has erasures.
function candidates(word,history,outerSlot){
 let feasible=0,tolerant=0
 for(let delay=0;delay<L;delay++){
    const right=history.length-1-delay
    for(let d=0;d<L;d++){
       let errors=0
       for(let i=0;i<L;i++){
          const mark=(word>>>(2*i))&3
          if(mark&&history[right-mod(outerSlot-delay-i-d)]!==mark)if(++errors>1)break
       }
       if(errors===0)feasible|=1<<d
       if(errors<=1)tolerant|=1<<d
    }
 }
 return {mask:feasible,tolerant}
}
// Each field sent is fixed-width. The only response is offset d, or 15 = wait.
function exchange(reports,policy,cap){
 let group=ALL,one=ALL,prior=0,reply=15,contradictions=0,ack=0,n=0
 for(const {mask,time,tolerant} of reports.slice(0,cap)){
   n++;ack=time
   if(policy==='oneError'){
     one=(one&mask)|(group&tolerant)
     group&=mask
     if(!one)contradictions++
     if(singleton(one))reply=Math.log2(one)
   }else if(policy==='vote'){
     // Only a report unique on its own votes. Conflicting votes do not reset a count.
     if(mask===0)contradictions++
     if(singleton(mask)){
       if(prior&mask)reply=Math.log2(mask)
       prior|=mask
     }
   }else{
     const before=group
     group&=mask
     if(group===0)contradictions++
     if(singleton(group)){
       if(policy==='first'||policy==='wait'&&singleton(before)&&mask!==ALL)
         reply=Math.log2(group)
       if(policy==='double'){
          if(prior===group)reply=Math.log2(group)
          else if(prior){group=0;contradictions++}
          else{prior=group;group=ALL}
       }
     }
   }
   if(reply!==15)break
 }
 return {reply,bits:n*34,ack,conflict:+(contradictions>0)}
}
const per=[],totals=[],sensor=[]
for(const start of [15100,25100])for(let seed=start;seed<start+128;seed++){
 const {frames}=simulate(read(dir,seed).series,{origin:30})
 const u=uniform(seed*314159+71),v=uniform(seed*131071+811),w=uniform(seed*530137+19)
 const outer=Math.floor(15*u()),inner=Math.floor(15*u()),target=mod(outer-inner)
 const forecasts=frames.map((_,t)=>{
   const launch=frames[t-L]?.out
   return launch?(launch.j+launch.spin+3)%3+1:0
 })
 const times=Array.from({length:8},(_,k)=>{
   const t=29+30*k,r=t+Math.floor(15*u()),ack=r+Math.floor(15*u())
   return {t,ack,history:forecasts.slice(r-28,r+1),slot:mod(outer+r)}
 })
 const noise=frames.map(()=>w()),loss=frames.map(()=>v())
 const flips=frames.map((f,t)=>['lower','upper'].map(k=>(frames[t-1]?.[k]??1)!==f[k]))
 for(const arm of arms){
   const r={start,seed,arm,contacts:0,correct:0,wrong:0,unknown:0}
   const arrivals=frames.map((f,t)=>{
     if(!f.inReach)return 0
     const side=+(f.Z.side>0)
     const bit=measured(arm,flips[t][side],flips[t-1][side],noise[t])
     const x=listen(f.Z.angle,bit)
     r.contacts++
     if(!x)r.unknown++
     else if(x===f.due.dest+1)r.correct++
     else r.wrong++
     return x
   })
   sensor.push(r)
   const lag=+(arm==='buffered')
   for(const pct of [0,25,50]){
      const reports=times.map(({t,ack,history,slot})=>{
        let word=0
        for(let i=t-14;i<=t;i++)if(loss[i]>=pct/100)word|=arrivals[i]<<(2*mod(inner+i))
        // The buffered sensor pairs the one-tick late transition with the earlier bearing.
        // Wait one tick to send. At receipt the outer clock excludes its newest forecast.
        if(process.argv.includes('--reports')&&arm==='clean'&&t<=119)
           console.log(JSON.stringify({seed,pct,ack,slot,history,word}))
        const {mask,tolerant}=candidates(word,history,slot)
        if(!r.wrong)assert(mask&(1<<target))
        return {mask,tolerant,time:ack+lag}
      })
      for(const cap of [4,8])for(const policy of ['first','wait','double','vote','oneError']){
         const {reply,bits,ack,conflict}=exchange(reports,policy,cap)
         let errors=0 // Post-decision grader only.
         for(const {t} of times.slice(0,bits/34))for(let j=t-14;j<=t;j++){
           if(loss[j]>=pct/100&&arrivals[j]&&arrivals[j]!==frames[j].due.dest+1)errors++
         }
         if(policy==='oneError'&&errors<=1)assert(reply===15||reply===target)
         per.push({start,seed,arm,pct,cap,policy,errors,correct:+(reply===target),wrong:+(reply!==15&&reply!==target),unknown:+(reply===15),bits,ack,conflict})
      }
   }
 }
}
function median(a){
 const x=a.map(r=>r.ack).sort((a,b)=>a-b)
 return x.length?(x[Math.floor(x.length/2)]+x[Math.floor((x.length-1)/2)])/2:''
}
const sensors=[]
for(const start of [15100,25100])for(const arm of arms){
 const rs=sensor.filter(x=>x.start===start&&x.arm===arm)
 sensors.push({start,arm,contacts:sum(rs,'contacts'),correct:sum(rs,'correct'),wrong:sum(rs,'wrong'),unknown:sum(rs,'unknown')})
 for(const pct of [0,25,50])for(const cap of [4,8])for(const policy of ['first','wait','double','vote','oneError']){
    const z=per.filter(r=>r.start===start&&r.arm===arm&&r.pct===pct&&r.cap===cap&&r.policy===policy)
    assert.equal(z.length,128)
    const good=z.filter(x=>x.correct)
    const row={start,arm,pct,cap,policy,correct:good.length,wrong:sum(z,'wrong'),unknown:sum(z,'unknown'),bits:sum(z,'bits'),medianHitTick:median(good),medianEndTick:median(z),endTickSum:sum(z,'ack'),conflictRuns:sum(z,'conflict'),overOneError:z.filter(x=>x.errors>1).length}
    assert.equal(row.correct+row.wrong+row.unknown,128)
    if(!sum(rs,'wrong'))assert.equal(row.wrong,0)
    if(['clean','buffered'].includes(arm)&&policy==='first'&&cap===4){
       const k=pct/25
       assert.equal(row.correct,(start===15100?[128,123,108]:[123,119,109])[k])
       assert.equal(row.bits,(start===15100?[5814,7820,10948]:[6494,8296,10302])[k])
    }
    totals.push(row)
 }
}
report('sensors',sensors)
report('stress',totals)
report('per-clock',per)
console.log('Verified',sensors.length,'sensor rows and',totals.length,'policies against',per.length,'seed conditions')
