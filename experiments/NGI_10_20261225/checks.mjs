// Exploratory after seeing the unrestricted results. A cheaper, assumption-dependent
// one-arm learner. Only changed recommendations can change the arrival bit.
import {forks,rng,draw,street} from './streets.mjs'
import {create,offer,act,update,cell} from './decide.mjs'
import {train} from './cases.mjs'
import {writeFileSync} from 'node:fs'
const dir=process.env.TEN_OUT||'.'
const modes=['two','fixed','unpaid','signed','arrivals','rare']
const banks=['balanced','deteriorating','tiesWin','tiesLose']
const blocks=[],perClock=[]
const stats=['visits','errors','paid','probes','score','real','loss','diff']
for(const bank of banks)for(let rep=0;rep<32;rep++){
 const u=rng(917328736+rep*10821)
 const learners=modes.map(()=>Array.from({length:15},()=>({n:0,m:0,sum:0})))
 for(let block=0;block<8;block++){
   const acc=bank==='deteriorating'&&block>=4?.70:.95
   const totals=modes.map(()=>Object.fromEntries(stats.map(k=>[k,0])))
   for(let j=0;j<32;j++){
     const w=draw(743381051,256*rep+32*block+j)
     const fork=forks[Math.floor(u()*(bank.startsWith('ties')?2:4))]
     const p=modes.map((name,i)=>[0,1].map(()=>create(!i?'two':i===1?'learned':i===2?'habit':'study','free',.10,train.high.cells)))
     for(const e of w.events){
       const r=street(e,fork,acc),z=u()
       if(!r.good&&bank.startsWith('ties'))r.both=bank==='tiesWin'
       for(let i=0;i<modes.length;i++){
         const name=modes[i],s=p[i][e.k],q=learners[i][cell(s.x,s.n)],a=totals[i]
         const probe=i>=3&&(name==='rare'?z<1/64:z<1/Math.sqrt(1+q.n))
         const request=probe||q.sum/(4+q.m)>.1
         const o=offer(s,false,i<3?-1:+request)
         const route=act(o,r.a,o.pay?r.cue:null)
         const y=+(r.both||r.good===route),changed=route!==o.dir*r.a
         const credit=changed?(2*y-1):0
         q.n++
         if(o.pay){
           q.m++
           q.sum+=name==='arrivals'?2*y-1:credit
         }
         update(s,o,r.a*route*(2*y-1))
         a.visits++;a.errors+=!!r.good&&!y;a.paid+=o.pay;a.probes+=probe
         // Scoring only, never passed to learner.
         a.score+=credit;a.real+=r.good?credit:0
       }
     }
   }
   for(let i=0;i<modes.length;i++){
     const a=totals[i]
     a.loss=a.errors+.1*a.paid;a.diff=a.loss-totals[0].loss
     perClock.push({bank,rep,block,acc,policy:modes[i],...a})
   }
 }
}
for(const bank of banks)for(const policy of modes)for(const block of [-1,0,1,2,3,4,5,6,7]){
 const rows=perClock.filter(a=>a.bank===bank&&a.policy===policy&&(a.block===block||block===-1))
 const a=Object.fromEntries(stats.map(k=>[k,+rows.reduce((v,r)=>v+r[k],0).toFixed(6)]))
 const deltas=Array.from({length:32},(_,rep)=>rows.filter(r=>r.rep===rep).reduce((v,r)=>v+r.diff,0)/rows.length)
 a.perHistory=a.diff/(32*rows.length)
 a.se=Math.sqrt(deltas.reduce((v,x)=>v+(x-a.perHistory)**2,0)/(32*31))
 blocks.push({bank,policy,block,...a})
}
for(const [name,rows] of Object.entries({checks:blocks,checks_detail:perClock})){
 const keys=Object.keys(rows[0])
 writeFileSync(dir+'/'+name+'.csv',[keys,...rows.map(r=>keys.map(k=>r[k]))].join('\n')+'\n')
}
console.log('Own-check estimates',blocks.length,'summary rows')
