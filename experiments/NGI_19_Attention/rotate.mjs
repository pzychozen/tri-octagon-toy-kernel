// Rotate the recorded horizontal vector relative to the observer, preserving
// vertical sign, phase histories, window timing, gate width and trigger logic.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {loadPair,calendar,replay} from './route.mjs'
const dir=process.argv[2],out=['seed,angle,sent,checks,tries,contact,own,foreign,netContact,netOwn,netForeign,lowerA,lowerB,lowerC,upperA,upperB,upperC']
for(let seed=10100;seed<10228;seed++){
 const pair=loadPair(dir,seed),s=pair.own.series
 const x=s.Z_vec0,y=s.Z_vec1
 let ref
 for(const angle of [0,120,15,-15,30,-30,60]){
   const a=Math.cos(Math.PI*angle/180),b=Math.sin(Math.PI*angle/180)
   s.Z_vec0=x.map((v,i)=>a*v-b*y[i]);s.Z_vec1=y.map((v,i)=>b*x[i]+a*v)
   const c=calendar(pair,15,30),baseline=replay(c,'align'),attempts=[]
   let turn=-1,checks=0
   const trial=replay(c,'align',-1,false,v=>{
     const k=Math.floor(v.t/12)
     if(turn===k||v.gapAge<8||!v.heard||v.miss<8||Math.floor(v.t%12/2)!==k%6||v.same)return false
     checks++
     if(!v.high)return false
     attempts.push(v);turn=k;return true
   })
   const old=baseline.counts,n=trial.counts
   const row=[n.sent,checks,attempts.length,n.contact,n.own,n.foreign,n.contact-old.contact,n.own-old.own,n.foreign-old.foreign]
   const sources=Array(6).fill(0)
   for(const v of attempts){
     const f=c.F[v.t+15]
     if(f?.own&&f.mask&(1<<(1-v.sign)))sources[v.s*3+v.j]++
   }
   if(angle===0)ref={row,sources}
   if(angle===120){
      assert.deepEqual(row,ref.row)
      for(let i=0;i<6;i++)assert.equal(sources[i],ref.sources[3*Math.floor(i/3)+(i+2)%3])
   }
   out.push([seed,angle,...row,...sources].join(','))
 }
}
const dest=new URL('rotate.csv',import.meta.url),text=out.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(dest,text)
else assert(readFileSync(dest,'utf8').replaceAll('\r','')===text)
console.log('Bearing sweeps',out.length-1)
