// Independent set implementation of the pilot listener for the replay.
// At each tick, process only one local observation and retain the last 31 domains.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,simulate,az,dist} from '../../NGI_18_Encounter/observer.mjs'

const names=['A','B','C','none'],numeric=[0,1,2,3]
const seed=15100,target=896,delay=15
const choices=[]
for(const before of [-1,1])for(const u of numeric)for(const j of numeric){
 const flip=+(u===j&&j!==3),after=flip?-before:before
 choices.push({before,u,j,flip,after,dest:j===3?3:(j-after+3)%3})
}
const reconstruct=()=>{
 const sets=new Map()
 function step(t,o){
   sets.delete(t-31)
   sets.set(t,choices.filter(x=>(t>=delay||x.u===3)&&(!o||
     (o.nearest===names[x.j]&&o.arrival===names[x.u]&&o.flip===x.flip))))
   let changed
   do{
      changed=false
      for(const [tick,items] of sets){
         const next=items.filter(x=>
            (!sets.has(tick-2)||sets.get(tick-2).some(y=>x.before===y.after))&&
            (!sets.has(tick+2)||sets.get(tick+2).some(y=>x.after===y.before))&&
            (!sets.has(tick-delay)||sets.get(tick-delay).some(y=>x.u===y.dest))&&
            (!sets.has(tick+delay)||sets.get(tick+delay).some(y=>x.dest===y.u)))
         assert(next.length>0,'contradiction')
         if(next.length!==items.length){sets.set(tick,next);changed=true}
      }
   }while(changed)
   if(!sets.has(target))return null
   const read=k=>[...new Set(sets.get(target).map(x=>x[k]))].sort((a,b)=>a-b)
   return {before:read('before'),after:read('after'),flip:read('flip'),launch:read('j').map(j=>names[j])}
 }
 return step
}
function sensor(frames){
 let x=seed+217081
 return frames.map((f,t)=>{
   x=(Math.imul(1664525,x)+1013904223)>>>0
   if(!f.inReach||x<2**30)return null
   const angle=f.Z.angle,which=t%2?'upper':'lower'
   const flip=+(f[which]!==frames[t-1][which])
   const nearest=names[(Math.floor((angle-30+1e-10)/120)+3)%3]
   const pins=[0,1,2].filter(i=>dist(angle,az(i))<=82+1e-9).map(i=>names[i])
   const arrival=flip?nearest:pins.find(c=>c!==nearest)
   assert(arrival)
   return {angle,nearest,pins,flip,arrival}
 })
}
const frames=simulate(read(process.argv[2],seed).series,{origin:30}).frames
const data=sensor(frames),step=reconstruct(),rows=[]
for(let t=0;t<=926;t++){
 const observation=data[t],belief=step(t,observation)
 if(t>=877)rows.push({t,end:t%2?'U':'L',observation,belief})
 if(t>=target){
    assert.deepEqual(belief.flip,t<913?[0,1]:[1])
    assert(belief.launch.includes(names[frames[target].out.j]))
    if(t===913)assert(belief.launch.length>1)
 }
 if(observation)assert.equal(observation.arrival,names[frames[t].due.dest])
}
assert.equal(data[target],null)
assert.deepEqual([data[894].nearest,data[909].arrival,data[898].nearest,data[913].arrival,data[898].flip],['C','B','A','C',1])
const f=frames[target],grader={t:target,flip:+f.flip,verdict:f.verdict,launch:names[f.out.j]}
assert.equal(grader.flip,1)
assert.equal(grader.verdict,'rejected')
const file=new URL('seed15100.json',import.meta.url)
const json=JSON.stringify({seed,target,rows,grader},null,2)+'\n'
if(process.argv.includes('--write'))writeFileSync(file,json)
else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),json)
console.log(JSON.stringify({rows:rows.filter(r=>[894,896,898,909,912,913,915,926].includes(r.t)),grader}))
