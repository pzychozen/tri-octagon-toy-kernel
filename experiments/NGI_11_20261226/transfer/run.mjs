import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
import {gzipSync} from 'node:zlib'
import {rng} from '../../NGI_10_20261225/streets.mjs'
import {start,copy,invited,before,choose,learn,decide,register,degrees} from './learner.mjs'
const N=16384,seed=92113601,price=.1
const policies=['pooled','routed','held','fixed','skip']
const env=[
 {name:'shared'},
 {name:'independent',link:'independent'},
 {name:'opposite',link:'opposite'},
 {name:'swap',link:'strong'},
 {name:'renamed',rename:true},
 {name:'B-reversed',B:.25},
 {name:'A-reversed',A:.05},
 {name:'A-weak',A:.52},
 {name:'A-zero',A:.50},
 {name:'failed-ties',closed:true},
 {name:'failed-biased',closed:true,biased:true},
 {name:'natural',invites:true},
 {name:'shared16',n:16},
 {name:'shared64',n:64},
 {name:'shared128',n:128}
]
const sample=u=>({a:u()<.5?-1:1,land:u(),align:u(),inspector:u(),tie:u()<.5?1:-1,probe:u()})
function road(t,direction,ability,q,mode={}){
  const good=t.land<.2?0:t.a*direction*(t.align<ability?1:-1)
  const both=t.land<.1&&!mode.closed
  const cue=good?good*(t.inspector<q?1:-1):mode.biased?t.a*direction:t.tie
  return {good,both,cue}
}
const arrival=(R,w)=>+(w.both||w.good===R)
function exposure(s,k,dir,d,q,t,mode,stats){
 const {D,pay}=before(s,k,t.a,t.probe,!mode.invites)
 const w=road(t,dir,d,q,mode)
 const R=choose(D,pay,pay?w.cue:null)
 const y=arrival(R,w)
 const {H,Z}=learn(s,k,t.a,D,pay,R,y)
 stats.events++;stats.paid+=pay;stats.errors+=!!w.good&&!y
 stats.H+=H;stats.Z+=Z
}
function init(){return {events:0,paid:0,errors:0,H:0,Z:0}}
const labels=['events','paid','errors','H','Z']
function prep(h){
 const u=rng(seed+523*h),dir=[u()<.5?1:-1,u()<.5?1:-1]
 const s=start(),p=init()
 for(let j=0;j<128;j++)exposure(s,0,dir[0],.95,.95,sample(u),{},p)
 for(let j=0;j<128||!invited(s,1);j++){
   if(j>=1024)throw Error('no B invitation')
   exposure(s,1,dir[1],.75,.95,sample(u),{},p)
 }
 const A=u()<.5?.70:.95,I=u()<.5?.70:.95,coin=u()<.5
 return {s,p,dir,A,I,coin,probes:Array.from({length:256},()=>sample(u)),B:sample(u)}
}
const norm=n=>Number(n.toFixed(10)),total=new Map(),budget=new Map(),flow=new Map()
const add=(m,k,n)=>m[k]=(m[k]||0)+n
function report(m,key,policy,results){
 const a=m.get(key)??{n:0}
 const loss=r=>r.err+price*r.pay
 const z=results[policy],u=loss(z)
 a.n++
 add(a,'checks',+z.pay);add(a,'errors',z.err);add(a,'cost',u)
 for(const p of ['fixed','held','skip']){
   if(!(p in results))continue
   const delta=u-loss(results[p])
   add(a,'diff_'+p,delta);add(a,'sq_'+p,delta*delta)
   add(a,'win_'+p,+(delta<0));add(a,'lose_'+p,+(delta>0))
 }
 m.set(key,a)
}
function rows(m,header){
 return [...m.entries()].map(([key,a])=>{
   const values=Object.fromEntries(header.map((k,i)=>[k,key.split(',')[i]]))
   const n=a.n
   const z={...values,n,checks:a.checks,errors:a.errors,cost:norm(a.errors+price*a.checks),mean:norm((a.errors+price*a.checks)/n)}
   for(const p of ['fixed','held','skip']){
     if(!('sq_'+p in a))continue
     const D=a['diff_'+p]
     z['vs_'+p]=norm(D/n)
     z['se_'+p]=norm(Math.sqrt(Math.max(0,a['sq_'+p]-D*D/n)/(n*(n-1))))
     z['win_'+p]=a['win_'+p];z['lose_'+p]=a['lose_'+p]
   }
   return z
 })
}
const logs=['h,scenario,warm,Aq,Bq,Bphi,Bx,Bn,Avisits,Apaid,Aerrors,H,Z,beforeDeg,afterDeg,D,advice,probe,paid,arrivals,errors']
const equalLogs=['h0,h1,scenario,historyChosen,errors']
const examples={},preserved=new Map()
let matches=0,checked=0,maxScore=0,maxAngle=0
const summarize=(r,f,p=policies)=>p.map(k=>+r[k][f]).join('')
function endpoint(h,t,mode){
 const s=copy(t.s),stats=init()
 const prior=register(s),len=mode.n??256
 for(let i=0;i<len;i++){
   exposure(s,0,t.dir[0],mode.A??.95,t.A,t.probes[i],mode,stats)
   if(prior[0]!==s.phi[1]||prior[1]!==s.x[1]||prior[2]!==s.n[1])throw Error('B overwritten')
 }
 checked+=len
 const Bq=mode.link==='independent'?t.I:mode.link==='strong'?.95:mode.link==='opposite'?(t.A===.95?.70:.95):t.A
 const ids=mode.rename?['J','I']:['I','J']
 const teacher=ids[0],subject=mode.link?ids[1]:ids[0]
 const {D,pay,priority}=decide(s,t.s,t.B.a,t.B.probe,teacher===subject)
 const number={fixed:1}
 for(const key of ['pooled','held','routed']){
   const scalarPriority=Math.abs(Math.sin(key==='pooled'||(key==='routed'&&teacher===subject)?s.tau:t.s.tau))
   assert(Math.abs(priority[key]-scalarPriority)<1e-10)
   number[key]=scalarPriority
 }
 const w=road(t.B,t.dir[1],mode.B??.75,Bq)
 const result={}
 for(const k of policies){
   const route=choose(D,pay[k],pay[k]?w.cue:null)
   const y=arrival(route,w)
   result[k]={pay:pay[k],err:+(!!w.good&&!y),y}
 }
 matches++
 maxScore=Math.max(maxScore,...s.phi.map((r,k)=>Math.abs(Math.cos(2*r)/(Math.sqrt(3)/2)-s.x[k])))
 maxAngle=Math.max(maxAngle,Math.abs(Math.atan2(Math.sin(s.theta-s.tau),Math.cos(s.theta-s.tau))))
 assert.deepEqual(register(s),prior)
 const a=flow.get(mode.name)??{trials:0,warm:0,warmErrors:0}
 a.trials++;a.warm+=t.p.paid;a.warmErrors+=t.p.errors
 for(const key of labels)add(a,key,stats[key])
 add(a,'pooledVsFixed',+(pay.pooled!==pay.fixed))
 add(a,'switches',+(pay.pooled!==pay.held))
 add(a,'defaultAligned',+(D===t.dir[1]*t.B.a))
 flow.set(mode.name,a)
 for(const subset of ['all',t.A===.70?'weakA':'strongA',Bq===.70?'weakB':'strongB']){
   for(const k of policies)report(total,[mode.name,subset,k].join(','),k,result)
 }
 logs.push([h,mode.name,t.p.paid,t.A,Bq,...prior,len,stats.paid,stats.errors,stats.H,stats.Z,degrees(t.s.theta),degrees(s.theta),D,t.B.a,t.B.probe,
   summarize(result,'pay'),summarize(result,'y'),summarize(result,'err')].join(','))
 const o={priority,number,result}
 return {o,detail:{history:h,scenario:mode.name,Aq:t.A,Bq,Bprior:prior,calibration:stats,initialDeg:degrees(t.s.theta),
   finalDeg:degrees(s.theta),Binput:{default:D,advice:t.B.a,probe:t.B.probe},Bretained:register(s),Bgrade:result}}
}
const scorePair=(h,coin,mode,x,y)=>{
 const results={},pick={}
 const order=['pooled','routed','held','fixed']
 for(const k of order){
   const f=x.priority[k],g=y.priority[k]
   const selected=f===g?coin:f>g
   const a=x.number[k],b=y.number[k]
   assert.equal(selected,a===b?coin:a>b)
   pick[k]=+!selected
   // The two ready participants see only the results of their own choice.
   // We reuse the held-out graders for exact paired evaluation of check vs skip.
   const first=x.result[selected?'fixed':'skip'],second=y.result[selected?'skip':'fixed']
   results[k]={pay:1,err:first.err+second.err}
 }
 for(const k of order)report(budget,[mode,k].join(','),k,results)
 equalLogs.push([h-1,h,mode,order.map(k=>pick[k]).join(''),summarize(results,'err',order)].join(','))
}
for(let h=0;h<N;h++){
 const t=prep(h),r={}
 for(const mode of env){
   const {o,detail}=endpoint(h,t,mode)
   r[mode.name]=detail
   if(h%2)scorePair(h,t.coin,mode.name,preserved.get(mode.name),o)
   else preserved.set(mode.name,o)
 }
 assert.deepEqual(r.shared.Bgrade,r.renamed.Bgrade)
 assert.deepEqual(r.shared.Bprior,r.swap.Bprior)
 assert.equal(r.shared.Bgrade.pooled.pay,r.swap.Bgrade.pooled.pay)
 if(r.swap.Bgrade.pooled.err>r.swap.Bgrade.held.err&&r.shared.Bgrade.pooled.err===r.shared.Bgrade.held.err){
   examples.harm??=[r.shared,r.swap]
 }
 if(r.shared.Bgrade.pooled.err<r.shared.Bgrade.held.err)examples.help??=r.shared
}
function write(file,content){
 const data=typeof content==='string'?Buffer.from(content):content
 if(process.env.TRANSFER11_VERIFY)assert(readFileSync(file).equals(data),file)
 else writeFileSync(file,data)
}
function csv(name,z){
 const header=Object.keys(z[0])
 write(name,[header,...z.map(row=>header.map(k=>row[k]))].join('\n')+'\n')
}
const all=rows(total,['case','subset','policy']),caps=rows(budget,['case','policy'])
csv('single.csv',all);csv('budget.csv',caps)
csv('exposure.csv',[...flow].map(([mode,a])=>({scenario:mode,...a,HoverZ:a.Z?norm(a.H/a.Z):'none'})))
write('histories.csv.gz',gzipSync(logs.join('\n')+'\n'))
write('paired.csv.gz',gzipSync(equalLogs.join('\n')+'\n'))
const info={N,seed,policies,matches,checked,maxScore,maxAngle,examples}
write('checks.json',JSON.stringify(info,null,2)+'\n')
console.log(process.env.TRANSFER11_VERIFY?'Matched':'Recorded',{matches,checked,maxScore,maxAngle},'saved examples',Object.keys(examples))
console.table(all.filter(z=>z.subset==='all'&&z.policy==='pooled').map(({case:c,checks,errors,vs_fixed,se_fixed,vs_held})=>({c,checks,errors,vs_fixed,se_fixed,vs_held})))
