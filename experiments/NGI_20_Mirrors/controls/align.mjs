// Independent reduction of the conjugate-pair check in reference.mjs.
import {loadPair,calendar,replay} from '../../NGI_19_Attention/route.mjs'
import {read} from '../../NGI_18_Encounter/observer.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const dir=process.argv[2], rows=[],totals={},worst={}
const ref=new Map(readFileSync(new URL('../reference.csv',import.meta.url),'utf8').trim().split(/\r?\n/).slice(1).map(line=>{
 const [seed,scope,key,n,,,def,D,spD,,ph,phD]=line.split(',')
 return [[seed,scope,key].join(','),[n,def,D,spD,ph,phD].map(Number)]
}))
function axis(x) {
 const a=x[0]+x[2]+x[4],b=x[1]+x[3]+x[5]
 return Math.hypot(a,b)<1e-9?null:Math.atan2(b,a)
}
function check(x,y,delta){
 // y -> exp(i delta)y, its conjugate -> exp(-i delta) conjugate(y).
 // Compute the overlaps z and h before this constant registration change.
 const ar=y[0]+y[2]+y[4],ai=y[1]+y[3]+y[5]
 const br=x[0]+x[2]+x[4],bi=x[1]+x[3]+x[5]
 let r=0,s=0
 for(let j=0;j<6;j+=2){
   r+=x[j]*y[j]+x[j+1]*y[j+1]
   s+=x[j]*y[j+1]-x[j+1]*y[j]
 }
 const hr=2*(ar*br+ai*bi)/3-r,hi=2*(ai*br-ar*bi)/3-s
 const base=r*r+s*s>=.99&&hr*hr+hi*hi>=.995
 const a=axis(x),b=axis(y),def=a!==null&&b!==null
 const d=def&&Math.cos(2*(a-b-delta))>=.99
 const h=base&&(hr*Math.cos(delta)-hi*Math.sin(delta))**2>=.995
 return [1,+def,+d,+(base&&d),+h,+(d&&h)]
}
const keys=['own','opposed90','other','matched','offset47','matched47']
for(const start of [14100,15100])for(let seed=start;seed<start+128;seed++){
 const pair=loadPair(dir,seed),C=calendar(pair,15,30)
 const own=pair.own.omega,other=pair.other.omega,far=read(dir,start+(seed-start+47)%128).omega
 // No later data or feedback enters the single registration.
 const zero=[own,other,far].map(s=>axis(s[0]))
 assert(zero.every(x=>x!==null))
 const d=zero[0]-zero[1],e=zero[0]-zero[2]
 let turn=-1
 const shot=new Set()
 const run=replay(C,'align',-1,true,v=>{
   const k=Math.floor(v.t/12)
   if(k===turn||!v.heard||v.miss<8||v.gapAge<8||v.same||!v.high||Math.floor(v.t%12/2)!==k%6)return false
   turn=k;shot.add(v.t);return true
 })
 for(const [k,src,ang] of [[0,own,0],[1,own,Math.PI/2],[2,other,0],[3,other,d],[4,far,0],[5,far,e]]){
   const ls={all:Array(6).fill(0),redirect:Array(6).fill(0)},max={all:0,redirect:0}
   for(const t of run.hits){
     const r=check(own[t],src[t-15],ang)
     const a=2*(axis(own[t])-axis(src[t-15])-ang)
     const err=Math.abs(Math.atan2(Math.sin(a),Math.cos(a)))
     max.all=Math.max(max.all,err)
     if(shot.has(t-15))max.redirect=Math.max(max.redirect,err)
     r.forEach((v,j)=>{ls.all[j]+=v;if(shot.has(t-15))ls.redirect[j]+=v})
   }
   for(const [scope,counts] of Object.entries(ls)){
     const key=keys[k],total=totals[[start,scope,key].join(',')]??=Array(6).fill(0)
     if([0,2,4].includes(k))assert.deepEqual(counts,ref.get([seed,scope,key].join(',')))
     counts.forEach((x,i)=>total[i]+=x)
     if(scope==='all')worst[key]=Math.max(worst[key]||0,max[scope])
     rows.push([seed,scope,key,ang,...counts,counts[0]?max[scope]:''].join(','))
   }
 }
}
console.log('cohort,scope,payload,n,defined,D,shapeParityD,pairedHalf,pairedHalfD')
for(const [k,v] of Object.entries(totals))console.log(k+','+v.join(','))
const url=new URL('align.csv',import.meta.url)
console.log('Maximum D residual in radians',worst)
const text=['seed,scope,payload,delta,n,defined,D,shapeParityD,pairedHalf,pairedHalfD,maxResidual',...rows].join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(url,text)
else assert.equal(readFileSync(url,'utf8').replaceAll('\r',''),text)
