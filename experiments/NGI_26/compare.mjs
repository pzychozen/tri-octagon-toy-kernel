// Compare two local forecasts for the SAME window before looking at the outcome.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
const names=['pNone','pA','pB','pC'],arms=['flip','nonflip','random','latest']
const best=p=>p.findIndex(z=>z>=Math.max(...p)-1e-12)
function frame([,a,b,c]){return [a+b+c,a-(b+c)/2,Math.sqrt(3)*(b-c)/2]}
function gap(a,b){
 const old=frame(a),now=frame(b),[m,x,y]=now.map((v,i)=>v-old[i])
 const squared=(4*m*m+2*(x*x+y*y))/3
 assert(Math.abs(squared-b.reduce((v,z,i)=>v+(z-a[i])**2,0))<1e-11)
 return Math.sqrt(squared)
}
const read=gunzipSync(readFileSync(new URL('futures/forecasts.csv.gz',import.meta.url))).toString().trim().split(/\r?\n/)
const head=read.shift().split(','),runs=new Map()
for(const row of read){
 const a=row.split(','),s=Object.fromEntries(head.map((k,i)=>[k,a[i]])),p=names.map(k=>+s[k])
 assert(Math.abs(p.reduce((a,b)=>a+b,0)-1)<1e-10)
 const key=s.regime+'-'+s.id
 if(!runs.has(key))runs.set(key,{id:s.id,regime:s.regime,seed:+s.seed,route:+s.route,action:+s.action,arms:{}})
 const h=runs.get(key)
 assert(+s.route===h.route&&+s.correct===+(best(p)===h.route))
 if(s.model==='inner'){
    if(h.p)assert.deepEqual(p,h.p)
    h.p=p
 }else (h.arms[s.model]??=[]).push({age:+s.age,p,write:+s.write})
}
function choose(p,checks){
 const old=best(p)
 let previous=-1
 const decisions=[]
 for(const {age,p:q,write} of checks){
   const current=best(q),change=current!==old
   decisions.push({age,current,change,gap:gap(p,q),write,margin:q[current]-q[old],repeat:change&&previous===current})
   previous=current
 }
 return decisions
}
const totals={},records=[]
for(const h of runs.values())for(const arm of arms){
 const steps=choose(h.p,h.arms[arm])
 assert.deepEqual(steps.map(q=>q.age),[120,240,360,480])
 const one=steps.find(v=>v.change),last=steps[3],old=best(h.p)
 const policies={first:one,final:last.change?last:null,repeat:steps.find(v=>v.repeat&&v.write),
   margin:steps.find(v=>v.margin>=.25),distance:steps.find(v=>v.change&&v.gap>=.5)}
 for(const [rule,selected] of Object.entries(policies)){
   // This line is the first use of the outcome in grading a comparison.
   const miss=h.route!==old
   const v={id:h.id,regime:h.regime,arm,rule,seed:h.seed,action:h.action,prior:old,tick:selected?.age??0,
    revised:selected?.current??old,gap:selected?.gap??0,actual:h.route}
   const tag=[h.regime,arm,rule].join('/')
   const t=totals[tag]??={regime:h.regime,arm,rule,n:0,missedInitially:0,alerts:0,corrected:0,falseAlarm:0,stillWrong:0,
      missedAlarm:0,by120:0,by240:0,by360:0,by480:0,net:0}
   t.n++;t.missedInitially+=+miss
   if(selected){
     t.alerts++;t['by'+selected.age]++
     if(!miss)t.falseAlarm++
     else if(v.revised===h.route)t.corrected++
     else t.stillWrong++
   }else if(miss)t.missedAlarm++
   t.net=t.corrected-t.falseAlarm
   if(arm==='latest')records.push(v)
 }
}
for(const t of Object.values(totals)){
 assert.equal(t.alerts,t.corrected+t.falseAlarm+t.stillWrong)
 assert.equal(t.missedInitially,t.corrected+t.stillWrong+t.missedAlarm)
 assert.equal(t.n,t.regime==='standard'?5563:697)
}
for(const [name,rs] of [['disagreement',Object.values(totals)],['decisions',records]]){
 const file=new URL(name+'.csv',import.meta.url)
 const text=[Object.keys(rs[0]),...rs.map(r=>Object.values(r))].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file,text)
 else assert(readFileSync(file,'utf8').replaceAll('\r','')===text)
}
console.log(runs.size,'trajectories,',runs.size*16,'geometric comparisons')
