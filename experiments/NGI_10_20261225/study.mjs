import {draw,banks,forks} from './streets.mjs'
import {run,configured,id,stats,referenceFor,worlds} from './cases.mjs'
import {writeFileSync} from 'node:fs'
import {gzipSync} from 'node:zlib'
const root=process.env.TEN_OUT||'.'
const n=1024
const cells=new Map(),deltas=new Map(),examples={},logs=[],rows=[]
const first=['trial','flip','learned','combined','two','sensorTrial']
let visits=0,paired=0,bSame=0
const fields=['condition','fork','h','length','cut',...stats]
for(let h=0;h<n;h++){
 const w=draw(banks.test,h),ref=referenceFor(w)
 const branches=[worlds(w,.95),worlds(w,.70),worlds(w,.95,true)]
 const hRows=new Map()
 for(const o of configured){
   const cond=id(o),set=branches[o.natural?2:o.acc===.95?0:1]
   const major=!o.natural&&o.price===.10&&o.acc===.95&&o.budget==='free'&&first.includes(o.policy)
   for(let i=0;i<forks.length;i++){
     const fork=forks[i],key=cond+','+fork
     const m=run(w,fork,set[i],o,ref)
     if(i===1||i===2)paired+=w.cut+4
     if(i)bSame+=w.N
     visits+=m.visits
     hRows.set(key,m)
     if(!cells.has(key))cells.set(key,{condition:cond,fork,histories:n,...Object.fromEntries(stats.map(k=>[k,0]))})
     const summary=cells.get(key)
     for(const k of stats)summary[k]+=m[k]
     m.penalty=+m.penalty.toFixed(5)
     logs.push([cond,fork,h,w.N,w.cut,...stats.map(k=>m[k])].join(','))
     if(major&&(!examples[o.policy+'_'+fork]&&m.errors||o.policy==='trial'&&!examples.falseCommit&&m.falseCommit)){
       const trace=[];run(w,fork,set[i],o,ref,trace)
       const row=trace.findIndex(e=>e.err)
       examples[o.policy+'_'+fork]??={h,policy:o.policy,fork,first:row,trace:trace.slice(0,row+1)}
       if(o.policy==='trial'&&m.falseCommit&&!examples.falseCommit){
         const stop=trace.findIndex(e=>e.op==='commit'&&Math.sign(e.next)!==e.target)
         examples.falseCommit={h,fork,trace:trace.slice(0,stop+1)}
       }
     }
   }
 }
 // Full within-history pairing, never treating visits as independent.
 for(const [key,m] of hRows){
   const [cond,fork]=key.split(','),base=cond.slice(0,cond.lastIndexOf('_')+1),p=cond.slice(base.length)
   for(const name of ['two','one','flip','trial','learned']){
     const control=hRows.get(base+name+','+fork)
     if(!control||p===name)continue
     const group=key+','+name
     if(!deltas.has(group))deltas.set(group,{condition:cond,fork,control:name})
     const dest=deltas.get(group)
     for(const k of ['penalty','errors','paid','during4','next12']){
       const d=m[k]-control[k]
       dest[k]=(dest[k]||0)+d
       dest[k+'SE']=(dest[k+'SE']||0)+d*d
     }
   }
 }
}
for(const v of deltas.values()){
 for(const k of ['penalty','errors','paid','during4','next12']){
   v[k+'SE']=Math.sqrt(Math.max(0,v[k+'SE']-v[k]*v[k]/n)/(n*(n-1)))
   v[k]/=n
 }
}
for(const r of cells.values())r.penalty=+r.penalty.toFixed(5)
function print(name,list){
 const keys=Object.keys(list[0])
 writeFileSync(root+'/'+name+'.csv',[keys.join(','),...list.map(r=>keys.map(k=>r[k]).join(','))].join('\n')+'\n')
}
print('results',[...cells.values()]);print('paired',[...deltas.values()])
writeFileSync(root+'/histories.csv.gz',gzipSync(fields.join(',')+'\n'+logs.join('\n')+'\n'))
writeFileSync(root+'/failures.json',JSON.stringify(examples,null,2)+'\n')
const counts={histories:n,conditions:cells.size,visits,matchedA:paired,matchedB:bSame}
writeFileSync(root+'/coverage.json',JSON.stringify(counts,null,2)+'\n')
console.log(counts)
