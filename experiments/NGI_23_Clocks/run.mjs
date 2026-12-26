import {experiment,observe,score,between,stream,mod,N,split,rows,rnd,LF} from './pilot/gaps.mjs'
import {clock,sensor,infer,exhaust} from './pins.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const [folder,limit='128']=process.argv.slice(2)
const add=(z,key,val=1)=>z[key]=(z[key]||0)+val
const points=[],grouped={},cases=[],examples=[]
function save(file,data){
 if(+limit<128)return
 if(typeof data!=='string'){
   const fields=Object.keys(data[0])
   data=[fields,...data.map(row=>fields.map(k=>row[k]??''))].map(row=>row.join(',')).join('\n')+'\n'
 }
 if(process.argv.includes('--write'))writeFileSync(new URL(file,import.meta.url),data)
 else assert.equal(readFileSync(new URL(file,import.meta.url),'utf8').replaceAll('\r',''),data)
}
function addRow(arr,target,z,m){
 arr.push(z)
 const acc=target[JSON.stringify(m)]??={...m}
 for(const [k,n] of Object.entries(z))if(k!=='seed'&&!(k in m))add(acc,k,n)
}
const signs=m=>split(m,rows(12))
function test(exp,seed,group,kind){
 const {visible,obs}=observe(exp,seed,kind)
 const m={group,kind}
 const samples=visible.map(sensor)
 const stamps=clock(samples),rot=clock(samples,351*rnd(seed,193)),slipped=clock(samples,0,120)
 const now=stamps.map(p=>p?.changed??null),late=stamps.map(p=>p?.late??null)
 const strict=stamps.map(p=>p?.strict??null)
 const held=stamps.latched
 const full=observe(exp,seed,kind,'raw',true)
 const linkFlags=Array(N).fill(null)
 for(const s of full.signals)linkFlags[s.t]=+s.different
 const {out}=stream(obs,'any'),unlinked=out[2]
 const linked=stream(full.obs,'link',[14]).out[0]
 for(const {t} of samples)if(held[t]!==null)assert.equal(held[t],linkFlags[t])
 const A=infer(obs,[]),B=infer(obs,now),C=infer(obs,strict),D=infer(obs,held)
 const ac=observe(exp,seed,kind,'accepted').obs
 const acceptedBase=infer(ac,[]),accepted=infer(ac,late),acceptedFull=infer(ac,held)
 const n=score(exp,obs,B),v=score(exp,ac,accepted)
 const gaps=between(obs,out[0],out[2]),baseParity=new Map(gaps.map(x=>[x.e,x.odd]))
 const z={...m,seed,n:visible.length,base:score(exp,obs,A).correct,pins:n.correct,wrong:n.wrong,strict:score(exp,obs,C).correct,full:score(exp,obs,D).correct,
   acceptedBase:score(exp,ac,acceptedBase).correct,acceptedPins:v.correct,acceptedWrong:v.wrong,acceptedFull:score(exp,ac,acceptedFull).correct,
   gaps:0,eligible:0,odd:0,even:0,baseSolved:0,paired:0,pairedOdd:0,wrongParity:0,combined:0,strictGaps:0,shuffledWrong:0,slipWrong:0,slipOpen:0,allHidden:exp.events.filter(f=>!obs[f.t]&&f.flip).length,hidden:0,located:0,early:0}
 assert(!n.wrong&&!v.wrong)
 assert(z.base<=z.pins&&z.pins<=z.full&&z.strict<=z.pins)
 assert(z.acceptedBase<=v.correct&&v.correct<=z.acceptedFull)
 let last=-1
 const saved=samples.filter(x=>stamps[x.t]&&stamps[x.t].dt>2).map(x=>stamps[x.t])
 const permutation=saved.slice()
 for(let i=permutation.length-1;i>0;i--){
   const j=Math.floor((i+1)*rnd(seed,70000+i))
   ;[permutation[i],permutation[j]]=[permutation[j],permutation[i]]
 }
 let ptr=0
 for(let i=0;i<samples.length;i++){
   const {t:e,j,k}=samples[i],r=last
   last=e
   assert.equal(signs(A[e]),signs(unlinked[e]))
   assert.equal(signs(D[e]),signs(linked[e]))
   assert.equal(signs(B[e])&signs(A[e]),signs(B[e]))
   assert.equal(signs(D[e])&signs(B[e]),signs(D[e]))
   assert.equal(now[e],rot[e]?.changed??null)
   assert.equal(now[e],late[e])
   if(stamps[e])assert.equal(now[e],linkFlags[e])
   if(r<0||e-r<=2)continue
   const ref=stamps[e]?permutation[ptr++]:null
   if(e+30>=N)continue
   z.gaps++
   let erased=0,count=0,located=0
   const ticks=[]
   for(let t=r+2;t<e;t+=2){
     const f=exp.frames[t]
     erased+=+f.inReach;count+=+f.flip
     if(f.flip)ticks.push(t)
     if(f.flip&&split(out[2][t+30],LF)===2)located++
   }
   assert.equal(held[e]^+obs[e].turn,count%2)
   const odd=count%2,pilot=baseParity.get(e),flip=+obs[e].turn
   assert(pilot===-1||pilot===odd)
   const answer=now[e]==null?-1:now[e]^flip
   if(answer>=0)assert.equal(answer,odd)
   if(!erased)continue // only the grader selects deliberate outages
   z.eligible++;z.hidden+=count;z.located+=located
   z[odd?'odd':'even']++
   z.baseSolved+=+(pilot>=0)
   z.combined+=+(pilot>=0||answer>=0)
   z.strictGaps+=+(strict[e]!=null)
   if(answer>=0){
     z.paired++;z.pairedOdd+=answer
     z.early+=+(pilot<0)
     z.wrongParity+=+(answer!==odd)
     const mixed=+(mod(ref.dest-ref.old)!==mod(k-j))^flip
     z.shuffledWrong+=+(mixed!==odd)
     const bad=slipped[e].changed
     if(bad==null)z.slipOpen++
     else z.slipWrong+=+((bad^flip)!==odd)
   }
   if(kind==='turn'){
     const prior=samples[i-1]
     const row={group,seed,r,e,held:held[e]^flip,age:e-r,old:prior.j,dest:prior.k,j,k,flip,pilot,answer,strict:strict[e]==null?-1:strict[e]^flip,erased,count,odd}
     cases.push(row)
     examples.push({...row,ticks})
   }
 }
 addRow(points,grouped,z,m)
}
console.log('Ring checks',exhaust())
for(const [group,bases] of [['original',[15100,25100]],['fresh',[35100]],['split',[35100]]]){
 for(const base of bases)for(let s=base;s<base+(+limit);s++){
   const exp=experiment(folder,s,group==='split'?s+10000:null)
   for(const kind of ['turn','10','clean','1','5','one','burst'])test(exp,s,group,kind)
 }
 const z=Object.values(grouped).filter(x=>x.group===group)
 console.log(z[0],z[1])
}
save('results.csv',Object.values(grouped))
save('seeds.csv',points)
save('cases.csv',cases)
save('cases.json',JSON.stringify(examples)+'\n')
