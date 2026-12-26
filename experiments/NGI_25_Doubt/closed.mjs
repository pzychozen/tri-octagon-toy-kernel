// The decision code has no delay argument. During deployment the only hypothesis
// state it uses is the portal counter register. A digital shadow checks the read.
import {inspect,assign} from './pins/store.mjs'
import {cell,create,update,record,value} from '../NGI_10_20261225/decide.mjs'
import {scene,pair,episode,full,cheap,knock,mod,hit,N,blank,coin} from './pilot/decide.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const folder=process.argv[3],bank=JSON.parse(readFileSync(new URL('../NGI_15_20261226/guard/bank.json',import.meta.url)))
const parent={timing:null,belief:'timing',strength:'belief',doubt:'strength',noPins:'weak',weak:'timing'}
const key=(m,p,mask,bin)=>p+12*(m==='timing'?0:m==='belief'?mask:m==='strength'?mask+8*(bin%5):m==='doubt'?mask+8*bin:m==='noPins'?bin:bin%5)
const tables=Object.fromEntries(Object.keys(parent).map(k=>[k,[]]))
function predict(m,a){
 const counts=tables[m][key(m,a.phase,a.word,a.bin)]
 if(counts&&Math.min(counts[0],counts[2])>=24)return +(value(counts)>.03)
 return parent[m]?predict(parent[m],a):0
}
let offers=0,completed=0
function actor(method,fixture,random){
 const f=fixture.f.map(o=>({counter:o.counter})),mind=create('study','free',.03,null)
 let digital=7,history=0,last=-1e6,next=0,pending=null,first=-1
 const stats={retries:0,reads:0,writes:assign(f,7),excluded:0,after:0}
 function tick(t,eligible,heard){
   if(heard){
     last=t;stats.reads++
     const fits=history>>>17,old=inspect(f)
     if(old!==(old&fits))stats.writes+=assign(f,old&fits)
     digital&=fits
     assert.equal(inspect(f),digital)
     if(!inspect(f)&&first<0){first=t;stats.excluded=1}
   }
   history=(history<<1|+eligible)&0xfffff
   // Two counter steps between successive local turns. All seven advance equally.
   for(let k=0;k<7;k++)f[k].counter=(f[k].counter+2)%12
   if(pending&&t-pending.t>=36){
     pending.y|=+heard
     if(t-pending.t===40){
       const a=pending
       if(method==='train'){
         for(const [m,table] of Object.entries(tables)){
           const k=key(m,a.phase,a.word,a.bin)
           table[k]??=[0,0,0,0]
           record(table,k,a.send,a.y)
         }
         completed++
       }
       update(mind,{freeze:false},2*a.y-1);pending=null
     }
   }
   if(!eligible)return 0
   if(t-last<=24)return 1
   if(t<next)return 0
   next=t+48
   const a={t,word:inspect(f),bin:cell(mind.x,mind.n),phase:t%12,y:0}
   assert.equal(a.word,digital)
   if(method==='train'){a.send=random(t);offers++}
   else a.send=predict(method,a)
   stats.retries+=a.send
   if(first>=0)stats.after+=a.send
   pending=a
   return a.send
 }
 return {tick,stats}
}
function run(e,mode,donor,method,id){
 const {L,Uexit,flags,replyOnly,D,b}=e
 const agent=actor(method,bank[id%bank.length],t=>+(coin(id,0,0,t,177)<.5))
 const acts=new Int8Array(N),tape=blank(),heard=blank()
 if(!replyOnly)for(let m=0;m<D;m++)if(Uexit[m]>=0)tape[m]=mod(Uexit[m]-1)
 let p=1,q=1
 for(let t=b;t<N;t+=2){
   const j=L.pin[t],d=heard[t]=hit(L,t,t<D?-1:tape[t-D])
   if(j>=0&&d===j)p=-p
   const send=acts[t]=agent.tick(t,j>=0,d>=0),m=t+D
   if(m>=N)continue
   const u=Uexit[m],k=mod(j-p)
   if(!(flags[m]^mode)){q=donor.qpost[m];tape[m]=donor.tape[m];continue}
   if(send&&u===k)q=-q
   if(u>=0&&(!replyOnly||send&&(e.upperReach[m]&(1<<k))))tape[m]=mod(u-q)
 }
 const result=episode(e,mode,{kind:'plan'},donor,acts)
 assert.deepEqual(result.heard,heard)
 assert(!replyOnly||!agent.stats.excluded)
 return {...result.log,...agent.stats,knocks:agent.stats.retries}
}
const rows=[],totals={}
function batch(base,train){
 let id=0
 for(let s=base;s<base+128;s++){
   const T=pair(s,folder)
   for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
     const env=scene(T,s,D,b,calendar)
     for(const replyOnly of [false,true]){
       const e={...env,replyOnly},donor=episode(e,2,full)
       for(const mode of [0,1]){
         function add(method,h){
           const item={seed:s,D,b,calendar,reply:+replyOnly,mode,method,launch:h.launch,retries:h.knocks,effects:h.effects,
              net100:100*h.effects-h.launch-2*h.knocks,reads:h.reads??0,writes:h.writes??0,excluded:h.excluded??0,after:h.after??0}
           rows.push(item)
           for(const group of ['all',calendar]){
             const row=totals[[group,method]]??={group,method,n:0}
             row.n++
             for(const k of Object.keys(item).slice(7))row[k]=(row[k]??0)+item[k]
           }
         }
         if(train)add('train',run(e,mode,donor,'train',id))
         else{
           for(const [m,policy] of Object.entries({recent:cheap(24),repeat:knock(48),stop:{...knock(48),stop:'interval',mask:56}}))
              add(m,episode(e,mode,policy,donor).log)
           for(const m of ['timing','belief','strength','doubt','noPins'])add(m,run(e,mode,donor,m,id))
         }
         id++
       }
     }
   }
 }
}
batch(75100,true)
assert.equal(offers,149891)
for(const v of Object.values(tables)){v.forEach(a=>Object.freeze(a));Object.freeze(v)}
batch(205100,false)
// Resample paired preparations, preserving every calendar, parity, mode,
// delay and convention inside the block. Exploratory percentile intervals.
const contrasts=[]
for(const group of ['all','paired','free']){
 const pairs=Array.from({length:128},()=>({}))
 for(const r of rows){
   if(r.method==='train'||group!=='all'&&r.calendar!==group)continue
   const pair=pairs[r.seed-205100]
   pair[r.method]=(pair[r.method]??0)+r.net100
 }
 for(const base of ['recent','noPins','belief','strength','repeat','stop']){
   const diffs=pairs.map(p=>p.doubt-p[base])
   // Park-Miller, restarted for paired comparison.
   let state=6151
   const samples=[]
   for(let rep=0;rep<10000;rep++){
      let delta=0
      for(let j=0;j<128;j++){state=16807*state%2147483647;delta+=diffs[Math.floor(state*128/2147483647)]}
      samples.push(delta)
   }
   samples.sort((a,b)=>a-b)
   const total=diffs.reduce((a,b)=>a+b,0)
   contrasts.push({group,base,delta100:total,wins:diffs.filter(v=>v>0).length,losses:diffs.filter(v=>v<0).length,
    removeTop100:total-Math.max(...diffs),removeBottom100:total-Math.min(...diffs),p025: samples[249],p975:samples[9749]})
 }
}
const fits=[]
for(const [m,table] of Object.entries(tables))table.forEach(([skip,skipHit,send,sendHit],k)=>fits.push({m,k,skip,skipHit,send,sendHit}))
for(const [name,rs] of [['closed',Object.values(totals)],['closed-rows',rows],['closed-fit',fits],['comparisons',contrasts]]){
 const file=new URL(name+'.csv',import.meta.url)
 const txt=[Object.keys(rs[0]),...rs.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file,txt)
 else assert(readFileSync(file,'utf8').replaceAll('\r','')===txt)
}
console.log('Offers',offers,'completed',completed,'histories',rows.length)
console.table(Object.values(totals).filter(r=>r.group==='all'))
