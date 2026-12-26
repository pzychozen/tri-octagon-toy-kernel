import {readFileSync,writeFileSync} from 'node:fs'
import {worlds} from './world.mjs'
import {rngFor} from '../NGI_05_20261225/continuous/receiver.mjs'
import assert from 'node:assert/strict'
export const out=process.env.NINE_OUT||'evidence'
export const load=name=>JSON.parse(readFileSync(out+'/'+name+'.json'))
export function csv(name,rows){
 const clean=v=>typeof v==='number'?Number(v.toFixed(8)):v
 writeFileSync(out+'/'+name+'.csv',[Object.keys(rows[0]),...rows.map(r=>Object.values(r).map(clean))].map(a=>a.join(',')).join('\n')+'\n')
}
export function interval(d){
 // Common bootstrap weights for paired history differences.
 const n=d.length,r=rngFor(9184991+n)
 const boot=Array.from({length:4000},()=>{
   let s=0
   for(let i=0;i<n;i++)s+=d[Math.floor(r()*n)]
   return s/n
 }).sort((a,b)=>a-b)
 return {mean:d.reduce((x,y)=>x+y)/n,lo:boot[99],hi:boot[3899]}
}
const tables=[],byHistory=[],pairs=[]
let events=0
for(const world of [...worlds,'relay']){
 const {all,size,stats,worst}=load(world)
 const main=world==='relay'?'relay':'phase'
 for(const [method,v] of Object.entries(all)){
   for(const [i,g] of v.entries())byHistory.push({world,method,h:i,...g.all,cost:g.all.failure+g.all.check*.2})
   for(const part of ['all','plus','minus','before','early','later','back','backLate','conflict']){
     const a=v.map(o=>o[part]).filter(Boolean)
     if(!a.length)continue
     const sum=f=>a.reduce((x,y)=>x+y[f],0)
     const n=sum('n'),q=sum('check'),bad=sum('bad'),fail=sum('failure'),unchecked=n-q
     if(part==='all')events+=n
     assert.equal(sum('accept')+sum('refuse'),bad)
     assert.equal(sum('unchecked')+sum('paidWrong'),bad)
     assert.equal(sum('wrongAdvice')+sum('ignored'),bad)
     const t={world,method,part,n,checks:q,ties:sum('ties'),missed:fail,wrong:bad,errRate:bad/n,
       wrongAccept:sum('accept'),wrongRefusal:sum('refuse'),unchecked,uncheckedBad:sum('unchecked'),
       uncheckedRate:unchecked?sum('unchecked')/unchecked:'',wrongFollow:sum('wrongAdvice'),wrongOppose:sum('ignored'),
       cost:fail+q*.2,perTrial:(fail+q*.2)/n,alarm:sum('alarm'),brier:sum('loss')/n,meanScore:sum('predict')/n,
       change:sum('changed'),retries:sum('retry'),corrupted:sum('mismatch'),adviceSlots:2*(n+sum('retry')),steps:sum('ticks')}
     tables.push(t)
   }
 }
 if(world==='surprise'||world==='constant'||world==='relay'){
  for(const [l,r] of [[main,world==='relay'?'disconnected':'uncertain'],...(world==='relay'?
    [['relay','rounded']]:[['phase','two'],['phase','inspect'],['phase','pooled'],['phase','shuffled'],['phase','stale'],['phase','frozen'],['targeted','random'],['targeted','periodic']])]){
   for(const period of ['all','early','later']){
     for(const [metric,f] of Object.entries({cost:x=>(x.failure+.2*x.check)/x.n,wrong:x=>x.bad/x.n,check:x=>x.check/x.n})){
       const differences=all[l].map((x,i)=>f(x[period])-f(all[r][i][period]))
       pairs.push({world,l,r,period,metric,histories:size,...interval(differences)})
     }
   }
  }
 }
}
csv('metrics',tables);csv('histories',byHistory);csv('differences',pairs)
console.log(events,'logged opportunities')
console.table(tables.filter(x=>['surprise','relay'].includes(x.world)&&x.part==='all').map(({method,n,checks,wrong,wrongAccept,wrongRefusal,missed,uncheckedRate,cost})=>({method,n,checks,wrong,wrongAccept,wrongRefusal,missed,uncheckedRate:+(+uncheckedRate).toFixed(4),cost})))
