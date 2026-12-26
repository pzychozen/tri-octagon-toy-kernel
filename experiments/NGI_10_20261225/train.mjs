import {banks,rng,forks,draw,street} from './streets.mjs'
import {create,offer,act,update,record,empty} from './decide.mjs'
import {writeFileSync} from 'node:fs'
function fit(acc){
 const cells=empty(),pooled=empty()
 const u=rng(banks.training+98785131)
 let errors=0
 for(let h=0;h<2048;h++){
   const w=draw(banks.training,h),fork=forks[Math.floor(u()*4)]
   const subjects=[0,1].map(()=>create('study','free',.10,cells))
   for(const e of w.events){
     const s=subjects[e.k],r=street(e,fork,acc)
     const o=offer(s,false,+(u()<.5)),route=act(o,r.a,o.pay?r.cue:null)
     const y=+(r.both||r.good===route)
     record(cells,o.k,o.pay,y);record(pooled,0,o.pay,y)
     update(s,o,route*r.a*(2*y-1))
     // For the accounting report only.
     errors+=+(r.good!==0&&!y)
   }
 }
 return {acc,cells,pooled:pooled[0],errors}
}
const train={high:fit(.95),low:fit(.70)}
writeFileSync((process.env.TEN_OUT||'.')+'/training.json',JSON.stringify(train,null,2)+'\n')
console.log('Training with randomized purchases',train.high.pooled,train.low.pooled)
