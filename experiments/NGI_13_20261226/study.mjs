import {bank,record,contact} from './teachers.mjs'
import {list,csv,read,json,rng,shuffle,order,world,zero,TAU,rot,label,ideal,dwell,ci,sum,avg,best,dist,arcs,clip,schedule} from './common.mjs'
import {event,score,maskFor,trainPacket,countCache} from './packets.mjs'
import assert from 'node:assert/strict'
const all=[],summaries=[],frozen=[],N=192,K=4096,arms=['contact','direct','centered','short','long']
const pack=row=>[row.u,row.v],mix=(p,v)=>sum(v.map((x,i)=>x*p[i]))
const cases=[['original',1823017,[.5,.45,.05]],['holdout',76299749,[.52,.36,.12]]]
const rowsOf=name=>read(name+'.csv').trim().split('\n').slice(1).map(s=>s.split(',').map(Number))
const initial=rowsOf('teachers')
const source=read('teachers.csv').split('\n')[0].split(',')
for(const [test,seed,split] of cases){
 const design=bank(seed,N,split)
 const shuffled=shuffle(list(N,i=>i),rng(seed+1131))
 // Stratified same-favorite reassignment, excluding the row itself. The opposite donor is separately matched.
 const mate=[],other=[]
 for(let i=0;i<3;i++){
   const h=shuffled.filter(j=>design[j].fav===i)
   const a=h.filter(j=>design[j].dir===1),b=h.filter(j=>design[j].dir===-1)
   h.forEach((j,k)=>mate[j]=h[(k+1)%h.length])
   a.forEach((j,k)=>{other[j]=b[k];other[b[k]]=j})
 }
 for(const mode of arms){
   const rows=design.map(r=>{
     if(mode==='contact'&&test==='original')return Object.fromEntries(source.map((k,j)=>[k,initial[r.h][j]]))
     return record(r,mode==='contact'?contact(r):trainPacket(r,mode))
   })
   const targets=[]
   for(const r of rows){
    const {h,fav,dir,longest}=r,counts=[r.n0,r.n1,r.n2]
    const short=best(counts.map(v=>-v)),second=(fav+dir+3)%3,third=3-fav-second
    const p=design[h].p,w=pack(r)
    assert(dist([r.scalarU,r.scalarV],w)<1e-10)
    frozen.push({test,mode,...r,short,secondHigh:+(counts[second]>counts[third]),shortRight:+(short===third)})
    const base={uniform:zero,longest:label(longest),avoid:label(short).map(x=>-x),trueFavorite:label(fav),held:w,teacher:[r.tu,r.tv],
      immediate:[r.nowU,r.nowV],scalar:[r.scalarU,r.scalarV],slip:rot(w,TAU/3),shuffled:pack(rows[mate[h]]),opposite:pack(rows[other[h]]),optimal:ideal(p)}
    // No evaluator intervention before these policies are set.
    const choices=Object.entries(base)
    const prior=choices.map(([name,v])=>({name,plan:schedule(v),v,acc:[0,0,0],n:[0,0,0],d:dwell(v)}))
    const draws=rng(seed+390197+3437*h)
    for(let j=0;j<K;j++){
      const i=order(p,draws()),t=draws(),ev=event(draws)
      for(const a of prior){
       a.n[i]++
       a.acc[i]+=score(maskFor(a.plan[i],t),ev)
      }
    }
    for(const {name,acc,n,d} of prior){
      const result={test,mode,h,arm:name,fav,dir,contact:mix(p,d),correct:sum(acc),bits:K,
        n0:n[0],n1:n[1],n2:n[2],errors0:n[0]-acc[0],errors1:n[1]-acc[1],errors2:n[2]-acc[2],
        bestErr:1-acc[fav]/n[fav],secondErr:1-acc[second]/n[second],rareErr:1-acc[third]/n[third]}
      targets.push(result);all.push(result)
    }
    assert.deepEqual(prior[4].acc,prior[6].acc)
    assert.deepEqual(prior[4].acc,prior[7].acc)
   }
   const by=arm=>targets.filter(t=>t.arm===arm)
   const copy=by('held')
   const costs=mode==='long'?240:24
   for(const arm of new Set(targets.map(t=>t.arm))){
     const a=by(arm)
     const [diff,low,high]=ci(copy.map((r,i)=>(r.correct-a[i].correct)/K))
     const [pc,lc,hc]=ci(copy.map((r,i)=>r.contact-a[i].contact))
     const [acc,lo,hi]=ci(a.map(r=>r.correct/K))
     const overhead=3500+costs*360+360+4096
     const rate=K*acc/(overhead+12*K)
     summaries.push({test,mode,arm,N,K,acc,lo,hi,diff,low,high,contact:avg(a.map(r=>r.contact)),pc,lc,hc,
      bestErr:avg(a.map(t=>t.bestErr)),secondErr:avg(a.map(t=>t.secondErr)),rareErr:avg(a.map(t=>t.rareErr)),
      rate,overhead,rateLow:K*lo/(overhead+12*K),rateHigh:K*hi/(overhead+12*K)})
   }
   const v=frozen.filter(r=>r.test===test&&r.mode===mode)
   console.log(test,mode,v.filter(r=>r.shortRight).length,v.filter(r=>r.longest===r.fav).length,
   summaries.filter(r=>r.test===test&&r.mode===mode&&['longest','held','avoid','uniform'].includes(r.arm)).map(r=>[r.arm,...[r.contact,r.acc,r.low,r.high].map(z=>+z.toFixed(5))]))
 }
}
csv('frozen',frozen);csv('packets',all);csv('policies',summaries)
console.log('Calibrated/cached responses',countCache())
