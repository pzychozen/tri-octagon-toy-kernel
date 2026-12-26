// Separate unannounced inspection-quality change, no quality or
// counterfactual labels to the participant. Each replicate learns from scratch.
import {banks,rng,draw,forks,street} from './streets.mjs'
import {create,offer,act,update,value,empty,record} from './decide.mjs'
import {train} from './cases.mjs'
import {writeFileSync} from 'node:fs'
const root=process.env.TEN_OUT||'.'
const policies=['two','highFixed','lowFixed','online','rolling','randomCost','permuted']
const m=()=>({visits:0,checks:0,probes:0,errors:0,loss:0,excess:0,emptyBuys:0})
const summary=[],sessions=[]
for(let rep=0;rep<32;rep++){
 const u=rng(734792+12347*rep),tables=policies.map(()=>empty()),memory=empty().map(()=>[]),shuffle=rng(2014546+rep)
 for(let block=0;block<8;block++){
   const acc=block<4?.95:.70
   const scores=policies.map(m)
   for(let j=0;j<32;j++){
     const fork=forks[Math.floor(u()*4)],w=draw(banks.online,rep*256+32*block+j)
     const p=policies.map((name,i)=>[0,1].map(()=>create(name==='two'||name==='randomCost'?'two':'online','free',.1,
       name==='highFixed'?train.high.cells:name==='lowFixed'?train.low.cells:tables[i])))
     for(const e of w.events){
       const r=street(e,fork,acc),coin=u()<.125?+(u()<.5):-1
       for(let i=0;i<policies.length;i++){
         const name=policies[i],s=p[i][e.k],a=scores[i],probe=i>=3&&coin!==-1
         // Both exploration arms pay for every inspection they actually take.
         // randomCost uses the same probes but otherwise follows two surprises.
         const o=offer(s,false,probe?coin:-1),route=act(o,r.a,o.pay?r.cue:null)
         const y=+(r.both||r.good===route)
         update(s,o,r.a*route*(2*y-1))
         if(probe&&name!=='randomCost'){
           const cell=name==='permuted'?Math.floor(15*shuffle()):o.k
           record(s.table,cell,o.pay,y)
           if(name==='rolling'){
             const f=memory[cell]
             f.push(2*o.pay+y)
             if(f.length>128){
               const v=f.shift(),idx=2*(v>>1)
               s.table[cell][idx]--;s.table[cell][idx+1]-=v%2
             }
           }
         }
         a.visits++;a.checks+=o.pay;a.probes+=probe;a.errors+=!!r.good&&!y
       }
     }
   }
   for(const [i,a] of scores.entries()){
     a.loss=a.errors+.10*a.checks
     a.excess=a.loss-scores[0].loss
     delete a.emptyBuys
     sessions.push({rep,block,acc,policy:policies[i],...a})
   }
 }
}
for(let block=0;block<8;block++)for(const policy of policies){
 const set=sessions.filter(a=>a.block===block&&a.policy===policy)
 const sum=k=>set.reduce((v,r)=>v+r[k],0),delta=sum('excess')/32
 summary.push({block,acc:set[0].acc,policy,visits:sum('visits'),checks:sum('checks'),probes:sum('probes'),errors:sum('errors'),
   loss:+sum('loss').toFixed(2),lossPerHistoryVsTwo:delta/32,se:Math.sqrt(set.reduce((v,r)=>v+(r.excess-delta)**2,0)/(32*31))/32})
}
for(const [name,rows] of Object.entries({online:summary,streams:sessions})){
 const cols=Object.keys(rows[0])
 writeFileSync(root+'/'+name+'.csv',[cols.join(','),...rows.map(row=>cols.map(k=>row[k]).join(','))].join('\n')+'\n')
}
console.log('Online experiment finished',sessions.length,'stream blocks')
