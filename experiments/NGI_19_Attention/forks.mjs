// Paired one-departure forks from a common history. No extra launch, no
// persistent pole write on the probe itself. Future meetings still evolve.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {loadPair,calendar,replay} from './route.mjs'
import {simulate} from '../NGI_18_Encounter/observer.mjs'
const dir=process.argv[2],write=process.argv.includes('--write')
function save(file,rows){
 const url=new URL(file,import.meta.url),cols=Object.keys(rows[0])
 const text=[cols,...rows.map(r=>cols.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 if(write)writeFileSync(url,text)
 else assert(readFileSync(url,'utf8').replaceAll('\r','')===text,file)
 console.log(file,rows.length)
}
const contexts=[],forks=[],bySeed=[],report=[]
const policies=['first','last','fire','pole','cue','both','reverse','legal','cueOnly','bothOnly']
const rules=['hold','always','side','verdict','local','reopen','align','opposed','pair','inverse']
const set=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i)
function choose(block,name){
 let q=0
 for(let n=0;n<block.length;n++){
   const x=block[n],periodic=name==='first'?n===0:name==='last'?n===7:false
   if(periodic)return [x,q]
   if(name==='first'||name==='last')continue
   if(!name.endsWith('Only')&&name!=='legal'&&n===7)return [x,q]
   if(name==='legal'){if(x.meeting)return [x,q];continue}
   if(name==='pole'){if(x.same)return [x,q];continue}
   if((name.startsWith('both')&&!x.same)||(name==='reverse'&&x.same))continue
   q++
   if(name==='fire'?!x.high:x.high)return [x,q]
 }
 return [null,q]
}
function direct(C,v){
 const f=C.F[v.t+C.delay],bit=1<<v.sign
 const old=!!(f?.mask&bit),alt=!!(f?.mask&(3-bit))
 return {old,alt,own:!!f?.own,foreign:!!f?.foreign}
}
function blockOf(visits,s){
 // First darkness at that source following real contact. Reopening before
 // the chosen launch cancels the search. It cannot be restarted here.
 let begun=false
 const block=[]
 for(const v of visits){
   if(v.s!==s)continue
   if(!begun&&v.heard&&v.miss>=8)begun=true
   if(!begun)continue
   if(v.miss<8)break
   block.push(v)
   if(block.length===8)break
 }
 return block
}
function body(C,base,rule,cohort){
 const {F,seed,origin,delay}=C
 for(let s=0;s<=1;s++){
   const block=blockOf(base.visits,s)
   const details={cohort,seed,origin,delay,rule,side:s,n:block.length,complete:+(block.length===8&&block[7].t+delay<F.length)}
   const log=new Map()
   function evaluate(v){
     if(!v)return {tick:-1,letter:-1,sign:-1,meeting:0,same:0,high:0,due:0,normal:0,access:0,gain:0,lost:0,newOwn:0,lostOwn:0,newForeign:0,lostForeign:0,netAccess:0,netOwn:0,netForeign:0,netFlips:0}
     if(log.has(v.t))return log.get(v.t)
     const {old,alt,own,foreign}=direct(C,v),a=base.counts
     const trial=replay(C,rule,v.t),b=trial.counts
     assert.equal(b.override,1);assert.equal(a.sent,b.sent)
     assert.equal(trial.depart[v.t],1-v.sign)
     for(let i=0;i<v.t;i++)assert.equal(trial.depart[i],base.depart[i])
     const gain=+(alt&&!old),lost=+(old&&!alt)
     const r={tick:v.t,letter:v.j,sign:v.sign,meeting:+v.meeting,same:+v.same,high:+v.high,due:+(v.t+delay<F.length),
        normal:+old,access:+alt,gain,lost,newOwn:gain*(+own),lostOwn:lost*(+own),newForeign:gain*(+foreign),lostForeign:lost*(+foreign),
        netAccess:b.contact-a.contact,netOwn:b.own-a.own,netForeign:b.foreign-a.foreign,netFlips:b.flips-a.flips}
     log.set(v.t,r)
     return r
   }
   for(const name of policies){
      const [v,q]=choose(block,name)
      forks.push({...details,name,tries:+!!v,checks:q,...evaluate(v)})
   }
   // Evaluate every possible single deviation only as a retrospective check.
   for(const [slot,v] of block.entries())contexts.push({...details,slot,...evaluate(v)})
 }
}
for(const seed of [24,...set(8110,8237),...set(9100,9227)]){
 const cohort=seed===24?'demo':seed<9000?'pilot':'replica'
 const pair=loadPair(dir,seed)
 for(const [delay,origin] of [[15,30],[13,30],[17,30],[15,0]]){
   const C=calendar(pair,delay,origin)
   if([24,8166,9100].includes(seed)){
     const ref=simulate(pair.own.series,{delay,origin})
     const {counts:b,passed}=replay(C,'always',-1,true)
     assert.deepEqual([b.sent,b.due,b.contact,b.own,b.meets,b.flips],[ref.last.sent,ref.last.arrived,ref.last.arrived-ref.last.blocked,ref.last.received,ref.last.meet,ref.last.flips])
     assert.deepEqual(passed,ref.frames.filter(x=>x.verdict==='received').map(x=>x.t))
   }
   let possible=0,opportunities=0,swappable=0
   for(const f of C.F)if(f.mask){opportunities++;possible+=+f.own;swappable+=+(f.mask!==3)}
   for(const rule of rules){
     const b=replay(C,rule,-1,true)
     if(rule==='align'||rule==='opposed')assert(b.counts.flips<=1)
     const summary={cohort,seed,delay,origin,rule,...b.counts,opportunities,possible,missed:possible-b.counts.own,swappable}
     if(seed===8166&&origin===30&&delay===15&&['side','local','verdict'].includes(rule))assert.equal(b.counts.own,rule==='side'?117:188)
     let restored=0,restoredOwn=0,fromFlip=0,fromFlipOwn=0,darkTrials=0,accessible=0,valuable=0,illegal=0,suffix=0,suffixUseful=0
     const last=[-1,-1],states=[0,0]
     for(const v of b.visits)if(v.meeting)last[v.s]=v.t
     for(const v of b.visits){
        const d=direct(C,v)
        const changed=v.sign!==states[v.s]
        states[v.s]=v.sign
        if(!v.heard||v.miss<8)continue
        darkTrials++
        if(d.old){
          restored++;restoredOwn+=+d.own
          if(changed&&!d.alt){fromFlip++;fromFlipOwn+=+d.own}
        }
        if(d.old||!d.alt)continue
        accessible++;valuable+=+d.own;illegal+=+!v.meeting
        if(v.t>last[v.s]){suffix++;suffixUseful+=+d.own}
     }
     assert(summary.missed>=valuable)
     if(seed===24&&origin===0)assert.equal(summary.own,70)
     bySeed.push({...summary,darkTrials,restored,restoredOwn,fromFlip,fromFlipOwn,accessible,valuable,illegal,suffix,suffixUseful})
     if(['always','local','side','align','pair'].includes(rule))body(C,b,rule,cohort)
     if(seed===8166&&delay===15&&origin===30){
       for(const v of b.visits){
         if(v.t>510)break
         const d=direct(C,v)
         report.push({rule,...v,arrival:v.t+delay,...d})
       }
     }
   }
 }
}
save('routing.csv',bySeed)
save('probes.csv',forks)
save('choices.csv',contexts)
save('witness.csv',report)
