// An explicitly keyed Z spring. No trigger payload or wake flag passed to B.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {read,tape,run} from '../../NGI_18_Encounter/observer.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {prepared} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const dir=process.argv[2],D=15
function calendar(seed){
  const A=read(dir,seed), B=read(dir,seed^1)
  const T=tape(A,A,seed,{origin:30,delay:D,reader:'relative',mixed:false})
  // Same eligible contacts under empty, own and neighbouring-seed payloads.
  // Rule 3 chooses direction by side alone, even at an empty encounter.
  assert.equal(T.p.period,12)
  const log=[]
  run(T,3,log)
  const hits=log.filter(r=>r[3]!==-1)
  if(seed===8166)assert.deepEqual([hits.length,hits.reduce((n,r)=>n+r[3],0)],[2386,117])
  if(hits.length<64)return
  return hits.slice(0,64).map(([t,side,j,own])=>{
    assert.equal(side,t%2) // tape tests actual 047 gatePair, Z and angular reach
    const a=A.omega[t],b=B.omega[t-D]
    let re=0,im=0
    for(let k=0;k<6;k+=2){
      re+=a[k]*b[k]+a[k+1]*b[k+1]
      im+=a[k]*b[k+1]-a[k+1]*b[k]
    }
    return {t,own,foreign:+(re*re+im*im>=.99)}
  })
}


function rng(seed){
 let n=seed>>>0
 return ()=>{n=(Math.imul(n,1664525)+1013904223)>>>0;return (n+.5)/4294967296}
}
function normal(u){
 const r=Math.sqrt(-2*Math.log(u())),a=2*Math.PI*u()
 return [r*Math.cos(a),r*Math.sin(a)]
}
// One short calibration session per counter pair. Stress tests keep this fixed.
let hi=0,lo=Infinity,peak=0
const u=rng(470019)
for(let i=0;i<12;i++)for(let j=0;j<12;j++){
 const A=prepared('A',u()*6,i,'Z'),B=prepared('B',u()*6,j,'Z')
 let nextH
 for(const on of [false,true]){
  const a=P.copy(A),b=P.copy(B),[x,y]=normal(u),[z]=normal(u)
  link(a,b,on,'spring')
  const level=Math.abs(springSignal(B.h+1e-9*x,B.v+1e-9*y,b.v+1e-9*z,b.z))
  if(on){lo=Math.min(level,lo);peak=Math.max(level,peak)}else hi=Math.max(level,hi)
 }
 // A same-tick amplitude edit cannot affect the old sender h in this force.
 for(const sign of [-1,1]){
  const a=P.copy(A),b=P.copy(B)
  P.transform(a,'scale',.01*sign)
  link(a,b,true,'spring')
  if(sign<0)nextH=b
  else assert.deepEqual(nextH,b)
 }
}
assert(hi<lo)
const threshold=(hi+lo)/2
console.log('Peak null, on range, threshold',hi,lo,peak,threshold)

const matrix=new Map(),example=[]
// First slot of a monitored window is a forced or absent contact. The source
// and listener maintain separate timers. Neither observes the other's timer.
function experiment(C,index,A,B,seed,start,background,arm,sigma,endSide=1){
 const a=P.copy(A),b=P.copy(B),last=C.at(-1).t,noise=rng(9231+seed*104729+start*1331)
 const own=i=>start>=0&&i>=start&&i<start+4
 const paid=i=>own(i)?C[i].own:background==='foreign'?C[i].foreign:0
 const possible=start>=0&&C.slice(start,start+4).some(c=>c.own)
 const witness=endSide===0
 let aUntil=-1,bUntil=-1,firstAlarm=-1,firstOuter=-1,firstRequest=-1
 const k={runs:1,possible:+possible,updates:0,innerChecks:0,outerChecks:0,monitor:0,requests:0,
   contacts:0,alarms:0,missedBits:0,foreignAlarms:0,spurious:0,awakeTicks:0,
   genuineHits:0,foreignHits:0}
 for(let t=0;t<=last;t++){
  k.updates++
  const slot=n=>n>=0&&n%12===endSide+2*(witness?3:Math.floor(n/12)%6)
  const i=index.get(t),sample=slot(t)&&t>aUntil&&i!==undefined
  if(sample)k.innerChecks++
  if(t<=bUntil){
   k.awakeTicks++
   if(i!==undefined){
    k.outerChecks++
    if(paid(i)){
     if(own(i)){k.genuineHits++;if(firstOuter<0)firstOuter=t}else k.foreignHits++
    }
   }
  }
  const requested=sample&&!!paid(i)
  if(requested){
   k.requests++;aUntil=t+24
   if(own(i)&&firstRequest<0)firstRequest=t
  }
  const transmit=requested&&arm!=='blocked'
  k.contacts+=+transmit
  const {h,v}=b
  link(a,b,transmit,'spring')
  // B can only read its local before/after measurements at assigned slots.
  const monitor=slot(t-(arm==='late'?1:0))&&t>bUntil
  const [x,y]=normal(noise),[z]=normal(noise)
  const alert=monitor&&Math.abs(springSignal(h+sigma*x,v+sigma*y,b.v+sigma*z,b.z))>threshold
  k.monitor+=+monitor
  if(alert){
    bUntil=t+24;k.alarms++
    if(!requested){k.spurious++}
    else if(!own(i))k.foreignAlarms++
    else if(firstAlarm<0)firstAlarm=t+1
  }
  if(requested&&!alert)k.missedBits++
  assert(a.m===0&&b.m===0&&Number.isFinite(a.v+b.v))
  if(witness&&(requested||alert||i!==undefined&&own(i)))
   example.push([arm,sigma,t,+requested,+transmit,+alert,firstOuter===t?1:0])
 }
 const key=[start<0?'only':'burst',background,arm,sigma,witness?'8166':'upper'].join(',')
 const extra={noAlarm:+(!k.alarms),falseRuns:+!!(k.spurious+k.foreignAlarms),
   noTrigger:+(possible&&firstRequest<0),noTrueWake:+(possible&&firstAlarm<0),
   trueWake:+(firstAlarm>=0),wakeDelay:firstAlarm<0?0:firstAlarm-C[start].t,
   wokeNoHit:+(firstAlarm>=0&&firstOuter<0),found:+(firstOuter>=0),
   missed:+(possible&&firstOuter<0),hitDelay:firstOuter<0?0:firstOuter-C[start].t}
 if(!matrix.has(key))matrix.set(key,{})
 const row=matrix.get(key)
 for(const [field,x] of Object.entries({...k,...extra}))row[field]=(row[field]??0)+x
}
const arms=[['keyed',1e-9],['keyed',1e-8],['keyed',1e-4],['keyed',1e-3],['blocked',1e-9],['late',1e-9]]
for(let seed=8110;seed<=8237;seed++){
 const C=calendar(seed)
 if(!C)continue
 const index=new Map(C.map((c,i)=>[c.t,i])),r=rng(700131+seed*17537)
 const A=prepared('A',6.28*r(),Math.floor(12*r()),'Z'),B=prepared('B',6.28*r(),Math.floor(12*r()),'Z')
 for(const [arm,sigma] of arms){
   if(seed===8166)experiment(C,index,A,B,seed,11,'empty',arm,sigma,0)
   for(const background of ['empty','foreign']){
    experiment(C,index,A,B,seed,-1,background,arm,sigma)
    if(background==='foreign'&&sigma!==1e-9)continue
    for(let start=8;start<=55;start++)experiment(C,index,A,B,seed,start,background,arm,sigma)
   }
 }
}
const totals=[]
for(const [key,row] of matrix){
 if(!totals.length)totals.push(['scenario','background','arm','sigma','clock',...Object.keys(row)])
 totals.push([key,...Object.values(row)])
 if(key.startsWith('burst,empty')&&key.endsWith('upper'))assert.equal(row.possible,2685)
}
// Match the earlier ideal-alarm replay on every aggregate at bench noise.
const ideal=readFileSync(new URL('results.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const cols=ideal.shift().split(',')
for(const line of ideal.filter(l=>l.startsWith('upper,')&&l.includes(',cycle,sentinel,'))){
 const row=line.split(',')
 const v=matrix.get(row[1]+','+row[2]+',keyed,1e-9,upper')
 for(const [k,j] of Object.entries({innerChecks:'inner',outerChecks:'outer',monitor:'polls',
        alarms:'commands',genuineHits:'outerHits',foreignHits:'outerFalse',foreignAlarms:'falseWakes',
        found:'detected',hitDelay:'delay',missed:'missed',awakeTicks:'awakeTicks'}))
   assert.equal(v[k],+row[cols.indexOf(j)],j)
}
for(const key of ['blocked','late'])assert.equal(matrix.get('burst,empty,'+key+',1e-9,upper').alarms,0)
function emit(name,arr){
 const body=arr.map(r=>r.join(',')).join('\n')+'\n'
 const file=new URL(name,import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(file,body)
 else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),body)
}
emit('spring.csv',totals)
emit('spring8166.csv',[['arm','sigma','t','command','spring','alarmAtNext','firstOuterHit'],...example])
console.log(matrix.get('burst,empty,keyed,1e-9,upper'))
