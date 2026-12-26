// Parent only. All axes, label generation, pre/post measurements, random
// inputs, teacher, test queries and expected outcomes stay on this side.
import {fork} from 'node:child_process'
import {once} from 'node:events'
import {readFileSync,mkdirSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {designs,feasible} from '../NGI_06_20261225/study.mjs'
import {scale,rngFor,rotate} from '../NGI_05_20261225/continuous/receiver.mjs'
import {tests,request} from './bank.mjs'
import {wrap} from './reader.mjs'
const {PI,sin,cos,max,abs,hypot,sign}=Math,D=PI/180
const batch=process.env.NGI_OUT||'evidence'
function read([r,i,a,b,c,d],[x,y]){
 const u=x*a+y*c,v=x*b+y*d
 const g=(r*u+i*v)/hypot(u,v)/hypot(r,i)
 return {g,sign:abs(g*hypot(r,i)*hypot(x,y))<1e-10?0:sign(g)}
}
const scores=(m,axes)=>axes.map(z=>read(m,z))
const ok=(p,L)=>p.every((x,i)=>x.sign===L[i])
const margin=(p,L)=>Math.min(...p.map((x,i)=>Math.asin(Math.min(1,Math.max(-1,x.g*L[i])))))/D
const flip=(L,j)=>L.map((x,k)=>j===k?-x:x)
const maxdiff=(x,y)=>max(...x.map((a,k)=>abs(a-y[k])))
const gains=o=>o.map(p=>p.g)
const gap=(a,b)=>abs(Math.atan2(a[0]*b[1]-b[0]*a[1],a[0]*b[0]+a[1]*b[1]))
const expectedK=d=>(PI-gap(scale(d.b.axes[2],d.labels[2]),scale(d.b.axes[3],d.labels[3])))/2
const ph=x=>Math.atan2(x[1],x[0])
export async function run(bank,name,b=0){
 const cfg=tests[name],ds=designs(bank==='fresh')
 const {policy,channel,tasks,onlyFirst,veto,center}=cfg
 const config={policy,channel,tasks,onlyFirst,veto,center,transform:cfg.transform,screen:cfg.screen}
 if(['vector','scalar','careful'].includes(policy))config.table=JSON.parse(readFileSync(batch+'/model.json')).weights[policy==='careful'?'vector':policy]
 const sub=fork(new URL('participant.mjs',import.meta.url),[],{serialization:'advanced',windowsHide:true,execArgv:[]})
 let failed
 const completion=once(sub,'exit').then(([c])=>{failed=c})
 async function ask(cmd,data,config){
   const result=once(sub,'message')
   sub.send({cmd,data,config})
   const v=await Promise.race([result,completion])
   assert(v,'Participant exited early with code '+failed)
   return v[0]
 }
 const runs=ds.map(({j,group,code,labels})=>({group,code,j,L:labels,events:[]}))
 const rows=[]
 try{
   await ask('start',ds.map(d=>[d.b.row,d.b.bearing,d.inside,.271+d.group]),config)
   let initial
   for(let h=0;h<4;h++){
     const obs=await ask('cue',ds.map(({b})=>{const {k,t}=b.lessons[h];return scale(b.axes[k],t)}))
     initial=await ask('bit',obs.map((o,i)=>{
       const {k,t}=ds[i].b.lessons[h];return o!==ds[i].labels[k]*sign(t)
     }))
   }
   for(const [i,x] of initial.entries()){
     const v=runs[i],a=scores(x,ds[i].b.axes)
     assert(ok(a,v.L));v.initial=gains(a);v.phase=ph(x)
   }
   for(const [round,task] of tasks.entries()){
     const tape=ds.map((d,i)=>request(cfg,d,i,bank,round,b))
     const returned=await ask('edit',tape)
     for(const [i,p] of returned.entries()){
       if(!p)continue
       const v=runs[i],z=ds[i].b.axes,{j,plant}=tape[i],{t,log,before,prior,after}=p
       const old=scores(prior,z),out=scores(after,z)
       const target=flip(v.L,j),desired=t.written?target:v.L
       const expected=t.written?flip(gains(old),j):gains(old)
       const err=maxdiff(gains(out).slice(0,t.written?2:4),expected.slice(0,t.written?2:4))
       const phaseError=abs(wrap(ph(after)-v.phase))
       const signs=ok(out,desired),protectedOK=ok(out.slice(2),v.L.slice(2))
       const good=signs&&err<1e-9
       const safe=signs&&[-5,5].every(deg=>ok(scores(after,z.map(u=>rotate(u,deg*D))),desired))
       const changed=log.heard!==null&&log.heard!==log.sent
       const action=t.action,asked=+(action==='ask')
       const alert=t.delta!==null&&abs(t.delta)>1e-8
       const missed=t.delta!==null&&!alert&&abs(plant.outer)>1e-5
       const wrong=+(alert&&phaseError>1e-8)
       const match=t.written&&good&&(task==='undo'||safe)
       const score=(t.written?(match?(changed?-12:1):-30):0)-.2*asked
       const row={i,group:v.group,code:v.code,round,j,task,action,key:t.key,reason:t.reason,
         possible:+feasible(z,target),sent:log.sent,heard:log.heard,ack:log.ack,echo:log.echo,
         substituted:+changed,passed:+(changed&&['write','geometry'].includes(t.reason)),
         writes:+t.written,valid:+match,wrongWrite:+(t.written&&!match),kept:+(!t.written&&good),
         signs:+signs,lost:+!protectedOK,newLoss:+(!protectedOK&&ok(old.slice(2),v.L.slice(2))),guard:+(t.written&&safe),err,phaseError,aspect:t.aspect??0,
         fired:+alert,repaired:+(alert&&!wrong),wrongRepair:wrong,missed:+missed,examined:+(t.delta!==null),
         undone:+(task==='undo'&&match&&maxdiff(gains(out).slice(0,2),v.initial.slice(0,2))<1e-9),
         asked,ticks:log.ticks,score,
         // Additional analog diagnostics. A missing reading is a refusal.
         permission:log.analog?.grant==null?'':+log.analog.grant,
         receivedK:log.analog?.k??'',limit:log.analog?.error??'',
         kOutside:log.analog?.k==null?'':+(abs(expectedK(ds[i])-log.analog.k)>log.analog.error+1e-9),
         badSense:log.analog?.sign?+(log.analog.sign!==sign(cos(2*v.phase))):''}
       rows.push(row);v.events.push({row,t,log,old:gains(old),out:gains(out),plant});v.L=desired
     }
   }
   const probes=ds.map(d=>d.b.axes.flatMap(z=>[scale(z,1.19),scale(z,-.83)]))
   const final=await ask('frozen',probes)
   for(const [i,os] of final.entries()){
     const v=runs[i]
     if(v.events.at(-1).row.signs)for(const [k,answer] of os.entries())assert.equal(answer,(k&1?-1:1)*v.L[k>>1])
   }
   await completion;assert.equal(failed,0)
 }finally{if(sub.connected)sub.kill()}
 function summarize(a){
   const info={n:a.length}
   for(const k of ['possible','substituted','passed','writes','valid','wrongWrite','kept','lost','newLoss','guard','fired','repaired','wrongRepair','missed','examined','undone','asked','ticks','score'])
     info[k]=+a.reduce((sum,r)=>sum+r[k],0).toFixed(4)
   for(const k of ['trust','keep','ask'])info[k]=a.filter(x=>x.action===k).length
   info.maxError=max(0,...a.map(r=>r.err))
   info.peak=max(0,...a.map(r=>r.aspect))
   info.falseGrants=a.filter(r=>r.ack===1&&r.substituted).length
   return info
 }
 const examples={}
 for(const [i,x] of runs.entries()){
   for(const [key,match] of Object.entries({first:i===0,edit:x.events[0].row.valid,loss:x.events.some(e=>e.row.lost),
      wrong:x.events.some(e=>e.row.wrongWrite||e.row.wrongRepair),error:x.events.some(e=>e.row.substituted),grant:x.events.some(e=>e.row.ack===1&&e.row.substituted),
      confirm:x.events.some(e=>e.row.asked),reject:x.events.some(e=>e.row.reason==='unconfirmed')})){
      if(match&&!examples[key])examples[key]={i,...x}
   }
 }
 const out=batch+'/'+bank+'/',stem=name+(cfg.dev?b:'')
 const summary={first:summarize(rows.filter(x=>!x.round)),later:summarize(rows.filter(x=>x.round)),all:summarize(rows)}
 mkdirSync(out,{recursive:true})
 writeFileSync(out+stem+'.json',JSON.stringify({cfg,summary,examples},null,1)+'\n')
 writeFileSync(out+stem+'.csv',[Object.keys(rows[0]),...rows.map(x=>Object.values(x))].map(x=>x.join(',')).join('\n')+'\n')
 const {first:f,later:t,all:a}=summary
 console.log(bank,stem,f.valid,f.wrongWrite,f.lost,t.repaired,t.wrongRepair,t.undone,a.writes,a.asked)
}
const names=(process.env.NGI_RUN??'pilot,clean').split(',')
const jobs=names.flatMap(name=>tests[name].dev?Array.from({length:4},(_,i)=>['original',name,i]):
 (tests[name].tasks.length===8?['fresh']:['original','fresh']).map(bank=>[bank,name]))
await Promise.all(Array.from({length:Number(process.env.NGI_WORKERS||9)},async()=>{
 while(jobs.length)await run(...jobs.shift())
}))
