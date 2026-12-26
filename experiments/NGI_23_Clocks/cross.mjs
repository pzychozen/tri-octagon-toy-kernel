// Cross the finite and contact-clock observers with genuinely offset gate schedules.
import {read} from '../NGI_18_Encounter/observer.mjs'
import {experiment,infer,measure,rng} from './independent/drift.mjs'
import {edge} from './pilot/gaps.mjs'
import {clock,sensor} from './pins.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'

function netRoute(t,a,b){
 if(!a)return edge(t,null,b)[0]
 const allow=turn=>edge(t,{...a,turn},b)[0]
 return a.net==null?allow(false)|allow(true):allow(!!a.net)
}
function tape(visible,n){
 const obs=Array(n).fill(null),hands=clock(visible.map(sensor))
 let last=-1
 for(const f of visible){
   const t=f.t
   const m=measure({bearing:f.Z.angle,change:f.flip,packet:f.due.payload})
   obs[t]={...m,local:last<0||t-last===2,mark:hands[t]?.late,held:hands.latched[t]}
   last=t
 }
 return obs
}
function score(obs,frames,mode,arm){
 const data=obs.map(a=>a&&({...a,net:a.local?a.change:a[arm]}))
 const {result,fail}=infer(data,mode,null,arm==='ordinary'?undefined:netRoute)
 assert.equal(fail,-1)
 const known=new Set()
 for(const {t,exit} of result)if(exit!=null){
    assert.equal(exit,frames[t].due.j)
    known.add(t)
 }
 return known
}

const results=[],sum={}
for(let seed=35100;seed<35228;seed++){
 const L=read(process.argv[2],seed),U=read(process.argv[2],seed+10000)
 for(const world of ['sync','jitter','coDrift','gate1']){
   const {frames}=experiment(L,U,seed,world)
   for(const loss of [0,10]){
     const visible=frames.filter(f=>!(f.t%2)&&f.inReach&&rng(seed,f.t)>=loss/100)
     const obs=tape(visible,frames.length)
     for(const mode of world==='jitter'?['slew']:['bank','slew']){
       const row={world,loss,mode,seed,heard:visible.length}
       let prev=new Set()
       for(const arm of ['ordinary','mark','held']){
          const known=visible.length?score(obs,frames,mode,arm):new Set()
          for(const t of prev)assert(known.has(t))
          prev=known
          row[arm]=known.size
       }
       row.wrong=0 // each issued address was checked above
       const z=sum[[world,loss,mode]]??={world,loss,mode}
       for(const k of ['heard','ordinary','mark','held','wrong'])z[k]=(z[k]||0)+row[k]
       results.push(row)
     }
   }
 }
}
for(const [f,rows] of [['cross.csv',Object.values(sum)],['cross-seeds.csv',results]]){
 const text=[Object.keys(rows[0]),...rows.map(Object.values)].map(row=>row.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(new URL(f,import.meta.url),text)
 else assert(readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','')===text)
}
console.table(Object.values(sum))
