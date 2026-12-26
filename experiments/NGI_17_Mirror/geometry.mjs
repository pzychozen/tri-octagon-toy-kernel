import {G,C,label,list,zero} from '../NGI_13_20261226/common.mjs'
import {planes} from '../NGI_13_20261226/stream/wire.mjs'
import {defaults,field} from '../../notebook/TriOcta_Lab/web/focus-field.js'
import assert from 'node:assert/strict'
const lower=[3,10,0,19],mirror=[4,11,7,24],roll=[11,4,7,34]
export const probe=(points,ends)=>{
 const b=ends[3],Q=points[b]
 let v=-1,y=0
 for(let j=0;j<3;j++){
  const a=ends[j],P=points[a]
  let r=Infinity
  for(let k=0;k<37;k++)if(k!==a&&k!==b){
   const [x,y,z]=points[k]
   r=Math.min(r,(P[0]-x)*(Q[0]-x)+(P[1]-y)*(Q[1]-y)+(P[2]-z)*(Q[2]-z))
   if(r<0)break
  }
  if(r>1e-11){assert.equal(v,-1);v=j;y=r}
 }
 return {v,y}
}
function draw(t,sigma=30){
 const L=G.sites(t,.885),U=G.sites(t+sigma,.885)
 const l=probe(L,lower),m=probe(L,mirror),r=probe(L,roll)
 assert.equal(l.v,m.v)
 const split=L.map((p,i)=>p[2]>0?U[i]:p)
 const rigid=L.map(p=>p[2]>0?G.turn(p,sigma):p)
 const inner=L.map((p,i)=>p[2]>0&&i>=18?G.turn(p,sigma):p)
 const a=probe(split,mirror),b=probe(split,roll)
 const fixed=probe(inner,mirror)
 assert.equal(l.v,probe(rigid,lower).v)
 assert.equal(l.v,probe(rigid,mirror).v)
 assert.equal(l.v,probe(split,lower).v)
 assert.equal(l.v,probe(inner,lower).v)
 assert.equal(a.v,probe(U,mirror).v)
 assert.equal(b.v,probe(U,roll).v)
 return {l,m,r,a,b,fixed}
}
export const changes=m=>m.filter((v,i)=>m[(i+359)%360]!==v).length
export const enabled=m=>m.filter(k=>k!==-1).length
function center(l,a,control){
 const u=control==='upperOff'?0:a.y,d=control==='lowerOff'?0:l.y
 if(!u&&!d)return -1
 const eta=.125*(u-d)/(u+d)
 const z=field({...defaults,tilt:eta},0,0).fz
 const swap=control==='swap'
 // Force points away from whichever end has the larger positive gap.
 const pick=control==='difference'?u>d:z<0
 if(!swap)assert.equal(pick,u>d)
 return pick!==swap?a.v:l.v
}
export function calendar(k){
 const w=k===6?zero:label(k%3).map(x=>k<3?-x:x),chart=planes(w)
 const rows=list(360,i=>draw(C.phase((i+.5)/360,w)/G.rad))
 // Retain only the central half of each eligible run, preserving
 // original per-route quotas. No time shift or rewiring to an unavailable site.
 const chosen=list(360,()=>-1)
 for(const route of [0,1,2]){
  const lowerIds=[],upperIds=[]
  rows.forEach(({l,b},i)=>{
   assert(l.v<0||b.v<0)
   if(l.v===route)lowerIds.push(i)
   if(b.v===route)upperIds.push(i)
  })
  const quota=lowerIds.length
  const ub=Math.min(Math.floor(quota/2),upperIds.length)
  for(const [ids,len] of [[lowerIds,quota-ub],[upperIds,ub]]){
   const i=ids.findIndex(j=>!ids.includes((j+359)%360))
   const ordered=ids.slice(i).concat(ids.slice(0,i)),start=Math.floor((ids.length-len)/2)
   ordered.slice(start,start+len).forEach(j=>chosen[j]=route)
  }
 }
 assert.deepEqual(chosen.toSorted(),[...chart].toSorted())
 const plans={}
 for(const [id,fn] of Object.entries({
  trimmed:(x,i)=>chosen[i],original:x=>x.l.v,mirror:x=>x.m.v,roll:x=>x.l.v<0?x.r.v:x.l.v,shift30:x=>x.l.v<0?x.a.v:x.l.v,
  flip30:x=>x.l.v<0?x.b.v:x.l.v,
  centerRoll:x=>center(x.l,x.r,'center'),swapRoll:x=>center(x.l,x.r,'swap'),diffRoll:x=>center(x.l,x.r,'difference'),rollOnly:x=>x.r.v,
  upper30:x=>x.a.v,rigid30:x=>x.m.v,inner30:x=>x.l.v<0?x.fixed.v:x.l.v,
  ...Object.fromEntries(['center','swap','upperOff','lowerOff','difference'].map(id=>[id,x=>center(x.l,x.a,id)])),
  stagger12:(x,j)=>rows[(31*j)%360].l.v,off:()=>-1
 })){
  const mask=rows.map(fn)
  const count=[0,0,0]
  const slots=list(30,i=>{
   const m=mask.slice(12*i,12*i+12),seen=new Set(),s=[]
   for(let j=0;j<12;j++){
    const r=m[j]
    if(r>=0&&!seen.has(r)){seen.add(r);count[r]++;s.push([r,j])}
   }
   return s
  })
  plans[id]={mask,count,slots,changes:changes(mask),active:enabled(mask)}
 }
 assert.deepEqual(plans.original.mask,[...chart])
 assert.deepEqual(plans.mirror.mask,[...chart])
 assert.deepEqual(plans.center.mask,plans.difference.mask)
 assert.deepEqual(plans.centerRoll.mask,plans.diffRoll.mask)
 assert.deepEqual(plans.center.mask,plans.shift30.mask)
 assert.deepEqual(plans.upperOff.mask,plans.original.mask)
 assert.deepEqual(plans.lowerOff.mask,plans.upper30.mask)
 return plans
}
export const cal=list(7,calendar)
const groups=(m,test)=>m.filter((x,i)=>test(x)&&!test(m[(i+m.length-1)%m.length])).length
export function angularScan(n=3600){
 const active=v=>v>=0
 const p=list(n,i=>G.sites((i+.5)*360/n,.885))
 const low=p.map(v=>probe(v,lower).v),up=p.map(v=>probe(v,mirror).v),ru=p.map(v=>probe(v,roll).v)
 assert.deepEqual(low,up);assert.deepEqual(low.toReversed(),ru)
 const stats=(degrees,a)=>{
  const u=list(n,i=>a[(i+Math.round(n*degrees/360))%n])
  const l=enabled(low),b=enabled(u),combined=low.map((v,j)=>v<0?u[j]:v)
  const total=enabled(combined),rate=x=>+(100*x/n).toFixed(4)
  return {degrees,lower:rate(l),upper:rate(b),overlap:rate(l+b-total),total:rate(total),runs:groups(combined,active),lowerRuns:groups(low,active),upperRuns:groups(u,active),changes:combined.filter((x,i)=>x!==combined[(i+n-1)%n]).length}
 }
 return {angle:list(121,i=>stats(i,up)),turned:list(121,i=>stats(i,ru))}
}
