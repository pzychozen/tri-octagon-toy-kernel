// Added gate controllers. All feedback is the endpoint's own first contact.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,simulate,readZ,defaults,dist,az} from '../../NGI_18_Encounter/observer.mjs'
const n=5000,delay=15
const policies=[['fixed',0],['lowerPre',0],['upperPre',0]]
for(const w of [12,24,48])for(const m of ['lowerOnce','lowerRepeat','lowerBlind','bothOnce','bothRepeat','bothBlind','upperRepeat'])policies.push([m,w])
// The gate actuator sees only local elapsed time and a latched contact bit.
function actuator(mode,side,w){
 const active=mode.startsWith(side?'upper':'lower')||mode.startsWith('both')
 let reached=false,offset=+(active&&mode.endsWith('Pre')),moves=0
 return {
  tick(t){
   if(active&&w&&t&&t%w===0&&(!reached||mode.endsWith('Blind'))&&(!moves||!mode.endsWith('Once'))){
    offset^=1;moves++
   }
   return offset
  },
  contact(){reached=true},
  moves(){return moves}
 }
}
function replay(traces,mask,seed,start,mode,w){
 const ctr=[actuator(mode,0,w),actuator(mode,1,w)]
 const first=[-1,-1],poles=[1,1],queue=[new Int8Array(n+delay).fill(-1),new Int8Array(n+delay).fill(-1)]
 let lower=0,upper=0,later=0,transient=0,last=-1,lowerOpen=0,upperOpen=0
 for(let t=0;t<n;t++)for(let side=0;side<2;side++){
  const shift=ctr[side].tick(t),g=(t+side*start+shift)%12
  const Z=traces[side][t]
  if(!(mask[g]&(1<<side))||!Z.valid||Z.side!==2*side-1)continue
  if(side)upperOpen++
  else lowerOpen++
  const incoming=queue[side][t]
  if(incoming>=0&&dist(Z.angle,az(incoming))<=defaults.width+1e-9){
   ctr[side].contact()
   if(first[side]<0)first[side]=t
   if(incoming===Z.j)poles[side]*=-1
   if(side)upper++
   else {
    lower++;last=t
    if(t>=first[0]+delay)later++
    if(t>=w&&t<w+delay)transient++
   }
  }
  queue[1-side][t+delay]=(Z.j-poles[side]+3)%3
 }
 return {start,mode,w,seed,first:first[0],last,upperFirst:first[1],lower,upper,later,transient,lowerOpen,upperOpen,
  lowerMoves:ctr[0].moves(),upperMoves:ctr[1].moves()}
}
const records=[],totals=[]
for(let seed=35100;seed<35228;seed++){
 const traces=[seed,seed+10000].map(x=>read(process.argv[2],x).series)
 const mask=simulate(traces[0],{origin:30},12).frames.map(f=>f.g.mask)
 assert.deepEqual(mask,[1,2,1,2,1,2,1,2,1,2,1,2])
 const Z=traces.map(s=>s.t.map(t=>readZ(s,t,defaults)))
 const oddLower=Z[0].filter((z,t)=>t%2&&z.valid&&z.side===-1).length
 for(const start of [0,1])for(const [mode,w] of policies){
  const r=replay(Z,mask,seed,start,mode,w)
  r.oddLower=oddLower
  if(start===1&&mode==='fixed')assert.equal(r.lower+r.upper,0)
  if(start===1&&mode==='lowerRepeat'&&w===12)assert.equal(!!r.lower,!!oddLower)
  if(start===1&&mode==='bothOnce')assert.equal(r.lower,r.transient)
  if(start===0&&mode==='fixed'){
   const series={t:traces[0].t}
   for(const key in traces[0])if(key!=='t')series[key]=series.t.map(t=>traces[t%2][key][t])
   const hits=simulate(series,{origin:30}).frames.filter(f=>f.inReach&&f.t%2===0)
   assert.equal(r.lower,hits.length);assert.equal(r.first,hits[0]?.t??-1)
  }
  records.push(r)
 }
}
const sum=(xs,k)=>xs.reduce((s,r)=>s+r[k],0)
for(const start of [0,1])for(const [mode,w] of policies){
 const rows=records.filter(r=>r.start===start&&r.mode===mode&&r.w===w)
 const first=rows.map(r=>r.first).filter(t=>t>=0).sort((x,y)=>x-y)
 const mid=first.length/2
 const median=mid?(first[Math.ceil(mid)-1]+first[Math.floor(mid)])/2:''
 const z={start,mode,w,active:first.length,inactive:128-first.length,median,repeat:rows.filter(r=>r.later>0).length,
  noLocal:rows.filter(r=>!r.lowerOpen).length,noSource:rows.filter(r=>!r.upperOpen).length,
  twoWays:rows.filter(r=>r.lower&&r.upper).length}
 for(const k of ['lower','upper','later','lowerMoves','upperMoves'])z[k]=sum(rows,k)
 totals.push(z)
}
assert.equal(totals[0].lower,30909)
for(const [name,data] of [['acquisition',totals],['acquisition_pairs',records]]){
 const path=new URL(name+'.csv',import.meta.url)
 const body=[Object.keys(data[0]),...data.map(Object.values)].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(path,body)
 else assert(readFileSync(path,'utf8').replaceAll('\r\n','\n')===body,'replay differs for '+name)
}
console.log('Verified',records.length,'paired trials in',totals.length,'conditions')
