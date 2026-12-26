// Control for the 35-tick duration sweep. Shift information into when to enable
// the spring. The gate does not carry a duration code in this alternative.
import assert from 'node:assert/strict'
import {existsSync,readFileSync,writeFileSync} from 'node:fs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {read,simulate} from '../../NGI_18_Encounter/observer.mjs'
const local=new URL('../../tri-octagon-toy-kernel/notebook/',import.meta.url)
const book=existsSync(local)?local:new URL('../../../notebook/',import.meta.url)
const web=file=>import(new URL('TriOcta_Lab/web/'+file+'.js',book))
const {preparePair}=await web('portal-gate-math')
const {portalPhysics:P}=await web('portal-math')
const {gatePair}=await web('return-gates')
const mod=t=>(t%15+15)%15
function rng(seed){
 let state=seed>>>0
 return ()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state+.5)/4294967296}
}
const u=rng(21099)
const gates=Array.from({length:12},(_,t)=>gatePair(30+30*t,.84,30,true,false).lower.open)
for(let t=0;t<12;t++)assert.equal(gatePair(30+30*t,.84,30,true,false).any,true)
assert.deepEqual(gates,Array.from({length:12},(_,i)=>i%2===0))
const cases=['untimed','mask','eitherMask','lowerLaunch','anyLaunch','lowerEncounter','anyEncounter','unreserved','oneTick','blocked']
const totals=Object.fromEntries(cases.map(arm=>[arm,{arm,n:0,good:0,wrong:0,declined:0,pulses:0,reads:0,wait:0,maxWait:0}]))
const rows=['seed,arm,slotA0,slotB0,request,signal,heard,computed,actual,result,reads']
for(let seed=25100;seed<25228;seed++){
 const pair=preparePair({a:'Z',b:'Z',ac:-1,bc:-1},[u()*6,u()*6,Math.floor(u()*12),Math.floor(u()*12)])
 const frames=simulate(read(process.argv[2],seed).series,{origin:30}).frames
 for(let j=0;j<15;j++){
   const k=Math.floor(15*u()),request=Math.floor(30*u())+1
   const noise=rng(1013*seed+j)
   const err=()=>1e-9*Math.sqrt(-2*Math.log(noise()))*Math.cos(2*Math.PI*noise())
   const eps=Array.from({length:148},()=>[err(),err(),err()])
   for(const arm of cases){
     const [a,b]=pair.map(P.copy)
     let sent=-1,heard=-1,result=null,pulses=0,reads=0
     for(let t=0;t<148;t++){
       const f=frames[t]
       const lower=gates[t%12]
       const event=arm==='eitherMask'?gatePair(30+30*(t%12),.84,30,true,false).any:arm==='lowerLaunch'?f.out?.side===-1:arm==='anyLaunch'?!!f.out:
         arm==='lowerEncounter'?f.inReach&&f.Z.side===-1:arm==='anyEncounter'?f.inReach:lower
       if(t>=request&&sent===-1&&event&&(arm==='untimed'||mod(t+j)===0))sent=t
       const on=arm==='unreserved'?lower:sent>=0&&t===sent+ +(arm==='oneTick')&&arm!=='blocked'
       pulses+=+on
       const h=b.h,v=b.v
       link(a,b,on,'spring')
       // Input to the reader is its local residual and its own current dial.
       const [x,y,z]=eps[t]
       reads++
       if(Math.abs(springSignal(h+x,v+y,b.v+z,b.z))>0.0003718742){
          result=mod(t+k);heard=t;break
       }
     }
     const actual=mod(k-j),label=result===null?'declined':result===actual?'good':'wrong'
     const s=totals[arm]
     s.n++;s[label]++;s.pulses+=pulses;s.reads+=reads
     if(sent>=0){s.wait+=sent-request;s.maxWait=Math.max(s.maxWait,sent-request)}
     rows.push([seed,arm,j,k,request,sent,heard,result,actual,label,reads].join(','))
   }
 }
}
assert.equal(totals.mask.good,1920)
assert.equal(totals.mask.maxWait,29)
assert.equal(totals.eitherMask.good,1920)
assert.equal(totals.eitherMask.maxWait,14)
assert.equal(totals.oneTick.wrong,1920)
assert.equal(totals.blocked.declined,1920)
function emit(name,lines){
 const f=new URL(name+'.csv',import.meta.url),data=lines.join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(f,data)
 else assert.equal(readFileSync(f,'utf8').replaceAll('\r',''),data)
}
emit('marker',rows)
emit('summary',[Object.keys(totals.mask).join(','),...Object.values(totals).map(s=>Object.values(s).join(','))])
console.table(Object.values(totals))
