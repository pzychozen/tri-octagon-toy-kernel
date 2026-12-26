// Parent only. All axes, label generation, pre/post measurements, random
// inputs, teacher, test queries and expected outcomes stay on this side.
import {fork} from 'node:child_process'
import {once} from 'node:events'
import {readFileSync,mkdirSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {designs,feasible} from '../NGI_06_20261225/study.mjs'
import {scale,rngFor,rotate} from '../NGI_05_20261225/continuous/receiver.mjs'
import {settings} from './policies.mjs'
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
function trial(d,i,fresh,cfg){
 const r=rngFor(501204+i+fresh*3000),s=()=>2*r()-1
 const commands=Array.from({length:cfg.rounds??(cfg.undo?2:1)},(_,index)=>{
   const jitter=s(),o=s(),w=s(),body=s()
   const j=!index||cfg.undo?d.j:+(s()>0)
   const shock={common:cfg.quiet?0:PI*jitter,outer:cfg.drift?o*D:(cfg.om||0)*2*PI/4096,
    inner:cfg.drift?w*D:(cfg.iw||0)*PI/127,body:cfg.six?0:body*PI}
   if(index>0&&cfg.fault)shock.outer=(cfg.fault===-1?o*35:cfg.fault)*D
   return {j,shock,control:{tickError:(cfg.err||0)*sign(w)}}
 })
 return commands
}
export async function run(bank,name){
 const cfg=settings[name],fresh=bank==='fresh',ds=designs(fresh)
 assert(cfg)
 const sub=fork(new URL('sealed.mjs',import.meta.url),[],{serialization:'advanced',windowsHide:true,execArgv:[]})
 let failed
 const completion=once(sub,'exit').then(([c])=>{failed=c})
 async function ask(cmd,data,policy){
   const result=once(sub,'message')
   sub.send({cmd,data,policy})
   const v=await Promise.race([result,completion])
   assert(v,'Participant exited early with code '+failed)
   return v[0]
 }
 const tape=ds.map((d,i)=>trial(d,i,+fresh,cfg))
 if(cfg.foreign)tape.forEach((x,i)=>x[0].control.foreign=expectedK(ds[(i+16)%ds.length]))
 const runs=ds.map(({j,group,code,labels})=>({group,code,j,L:labels,events:[]}))
 const rows=[]
 try{
   const {fault,err,quiet,drift,om,iw,...policy}=cfg
   await ask('start',ds.map(d=>[d.b.row,d.b.bearing,d.inside,.271+d.group]),policy)
   let initial
   for(let h=0;h<4;h++){
     const obs=await ask('cue',ds.map(({b})=>{const {k,t}=b.lessons[h];return scale(b.axes[k],t)}))
     initial=await ask('correct',obs.map((o,i)=>{
       const {k,t}=ds[i].b.lessons[h];return o!==ds[i].labels[k]*sign(t)
     }))
   }
   for(const [i,x] of initial.entries()){
     const v=runs[i]
     if(typeof x==='number'){v.fail=x;continue}
     const start=scores(x,ds[i].b.axes)
     assert(ok(start,v.L))
     v.initial=gains(start)
   }
   for(let round=0;round<tape[0].length;round++){
     const returned=await ask('request',tape.map(x=>x[round]))
     for(const [i,p] of returned.entries()){
       if(!p)continue
       const v=runs[i],z=ds[i].b.axes,{j}=tape[i][round],{reply:a,before,after}=p
       const prior=scores(before,z),out=scores(after,z)
       const target=flip(v.L,j),desired=a.ok?target:v.L
       const possible=feasible(z,target)
       const old=gains(prior),next=gains(out)
       const expected=a.ok?flip(old,j):old
       const err=maxdiff(next.slice(0,a.ok?2:4),expected.slice(0,a.ok?2:4))
       const signs=ok(out,desired),protectedOK=ok(out.slice(2),v.L.slice(2))
       const good=signs&&err<1e-9
       const safe=signs&&[-5,5].every(deg=>ok(scores(after,z.map(u=>rotate(u,deg*D))),desired))
       const row={group:v.group,code:v.code,round,j,possible:+possible,accepted:+a.ok,reason:a.why||'write',
         validBefore:+ok(prior,v.L),strict:+(a.ok&&good),preserved:+(!a.ok&&good),signs:+signs,
         laterLost:+!protectedOK,newLoss:+(!protectedOK&&ok(prior.slice(2),v.L.slice(2))),
         guard5:+(a.ok&&safe),err,aspect:a.asp??0,r:a.r??0,count:a.count??'',ticks:a.ticks,
         undone:+(!!cfg.undo&&round===1&&a.ok&&good&&maxdiff(next.slice(0,2),v.initial.slice(0,2))<1e-9)}
       if(cfg.monitor){
         row.estimate=p.estimate??''
         row.alert=+(p.estimate!==null&&abs(p.estimate)>1e-8)
         row.trueSlip=tape[i][round].shock.outer
       }
       rows.push(row)
       v.events.push({row,old,next})
       v.L=desired
     }
   }
   const probes=ds.map(d=>d.b.axes.flatMap(z=>[scale(z,1.19),scale(z,-.83)]))
   const final=await ask('frozen',probes)
   for(const [i,os] of final.entries()){
     const v=runs[i]
     if(v.fail||v.events.length===0)continue
     const last=v.events.at(-1)
     for(const [k,[answer,gain]] of os.entries()){
       const j=k>>1,h=(k&1)?-1:1
       assert(abs(gain-h*last.next[j])<1e-9)
       if(last.row.signs)assert.equal(answer,h*v.L[j])
     }
   }
   await completion
   assert.equal(failed,0)
 }finally{if(sub.connected)sub.kill()}
 const summary={bank,name,trainingRejected:runs.filter(v=>v.fail).length}
 const sum=(k,a)=>a.reduce((acc,r)=>acc+r[k],0)
 for(const [prefix,arr] of [['first',rows.filter(r=>r.round===0)],['total',rows]]){
   const s={n:arr.length}
   for(const k of ['possible','accepted','strict','preserved','signs','laterLost','newLoss','guard5','undone','ticks','validBefore'])s[k]=sum(k,arr)
   s.refused=s.n-s.accepted
   s.infeasibleWrites=arr.filter(r=>!r.possible&&r.accepted).length
   s.marginLoss=arr.filter(r=>r.accepted&&r.signs&&!r.guard5).length
   s.peakAspect=max(...arr.map(r=>r.aspect))
   s.maxError=max(...arr.map(r=>r.err))
   for(const k of ['frame','ambiguous','parity','geometry','end'])s[k]=arr.filter(r=>r.reason===k).length
   summary[prefix]=s
 }
 summary.full=runs.filter(x=>!x.fail&&x.events.every(e=>e.row.strict||e.row.preserved)).length
 const examples={}
 for(const [i,x] of runs.entries()){
   for(const [key,match] of Object.entries({first:i===0,trained:x.fail,edit:x.events[0]?.row.strict,loss:x.events.some(e=>e.row.laterLost),
      guard:x.events.some(e=>e.row.accepted&&!e.row.guard5),alarm:x.events.some(e=>['parity','frame'].includes(e.row.reason)),
      refused:x.events.some(e=>e.row.possible&&!e.row.accepted),failure:x.events.some(e=>!(e.row.strict||e.row.preserved))})){
      if(match&&!examples[key])examples[key]={i,commands:tape[i],...x}
   }
 }
 const out=batch+'/'+bank+'/'
 mkdirSync(out,{recursive:true})
 writeFileSync(out+name+'.json',JSON.stringify({cfg,summary,examples},null,1)+'\n')
 writeFileSync(out+name+'.csv',[Object.keys(rows[0]),...rows.map(x=>Object.values(x))].map(x=>x.join(',')).join('\n')+'\n')
 const {first:f,total:t}=summary
 console.log(bank,name,summary.trainingRejected,f.accepted,f.strict,f.laterLost,f.guard5,t.strict,t.undone,t.laterLost,summary.full)
}
const args=(process.env.NGI_RUN??Object.keys(settings).join(',')).split(',')
const jobs=args.flatMap(name=>['original','fresh'].map(bank=>[bank,name]))
await Promise.all(Array.from({length:Number(process.env.NGI_WORKERS||7)},async()=>{
 while(jobs.length)await run(...jobs.shift())
}))
