import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {G} from '../NGI_12_20261226/common.mjs'
import {clock} from '../NGI_12_20261226/timing.mjs'
import {target,portalPhysics as P} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {prepared,free,write} from '../../notebook/TriOcta_Lab/web/portal-gate-math.js'
export {P,free,write,G}
export const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','')
export function emit(f,data){
 if(process.env.NGI13_VERIFY)assert.equal(read(f)===data,true,'Evidence mismatch '+f)
 else writeFileSync(new URL(f,import.meta.url),data)
 console.log(process.env.NGI13_VERIFY?'Verified':'Wrote',f,data.length)
}
export const json=(name,obj)=>emit(name+'.json',JSON.stringify(obj,null,2)+'\n')
export function csv(name,rows){
 const fields=Object.keys(rows[0])
 const values=rows.map(r=>fields.map(k=>{assert(r[k]!==undefined&&!(typeof r[k]==='number'&&!Number.isFinite(r[k])));return r[k]}).join(','))
 emit(name+'.csv',[fields.join(','),...values].join('\n')+'\n')
}
export const list=(n,f)=>Array.from({length:n},(_,i)=>f(i))
export const sum=xs=>xs.reduce((a,b)=>a+b,0),avg=xs=>sum(xs)/xs.length
export function ci(xs){const m=avg(xs),n=xs.length,half=1.96*Math.sqrt(avg(xs.map(x=>(x-m)**2))/(n-1));return [m,m-half,m+half]}
export function rng(seed){let x=seed|0;return ()=>{x=x+0x6D2B79F5|0;let t=Math.imul(x^(x>>>15),1|x);t=t+Math.imul(t^(t>>>7),61|t)^t;return ((t^(t>>>14))>>>0)/4294967296}}
export function shuffle(a,u){a=a.slice();for(let i=a.length-1;i>0;i--){let j=Math.floor(u()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
export const C=clock(),TAU=2*Math.PI,R=.75,zero=[0,0],unit=t=>[Math.cos(t),Math.sin(t)],rot=C.physical
export const dot=([x,y],[a,b])=>x*a+y*b,dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])
export const clip=w=>w.map(x=>x/Math.max(1,Math.hypot(...w)/R))
export const ids=[3,10,0],routes=[0,1,2],best=a=>a.indexOf(Math.max(...a))
export function test(i,t){
 const p=G.sites(t/G.rad,.885)
 for(let j=0;j<37;j++)if(j!==19&&j!==ids[i]&&G.dot(G.sub(p[j],p[ids[i]]),G.sub(p[j],p[19]))<=1e-11)return false
 return true
}
export const arcs=routes.map(i=>{
 const x=(75+120*i)*G.rad
 function side(s){let a=0,b=Math.PI/3;assert(test(i,x)&&!test(i,x+s*b))
  for(let j=0;j<52;j++){const v=(a+b)/2;if(test(i,x+s*v))a=v;else b=v}return x+s*(a+b)/2}
 const l=side(-1),h=side(1)
 return {l,h,width:h-l,center:(h+l)/2,e:unit((h+l)/2)}
})
export const W=arcs[0].width,L=W/TAU,S=Math.sin(W/2)/Math.PI
export const dwell=w=>arcs.map(a=>L+S*dot(w,a.e))
export const ideal=p=>{const q=[0,1].map(d=>sum(routes.map(i=>p[i]*arcs[i].e[d])));return Math.hypot(...q)<1e-10?zero:q.map(x=>R*x/Math.hypot(...q))}
export const label=i=>arcs[i].e.map(x=>x*R)
export function schedule(w){return arcs.map(a=>[C.time(a.l,w),C.time(a.h,w)])}
export function routeAt(plan,t){
 for(let i=0;i<3;i++){const a=plan[i];if(t>=a[0]&&t<a[1])return i}
 return -1
}
export const order=(p,u)=>u<p[0]?0:u<p[0]+p[1]?1:2
export function world(fav,dir,split=[.5,.45,.05]){
 const p=[];for(let j=0;j<3;j++)p[(fav+j*dir+3)%3]=split[j]
 return p
}
export const states=['A','B'].map(s=>list(4,c=>prepared(s,0,c,'Z')))
export const config={a:'Z',b:'Z',message:'scale',beta:0,route:'spring'}
// The reader sees only receiver measurements, in temporal order.
function observe(b,samples){
 const counts=[];let active=false,old=b
 for(const next of samples){
   const f=next.v-.8*old.v-.05*next.z+.30*(old.h-target)
   if(Math.abs(f)>1e-8){if(!active)counts.push(0);counts[counts.length-1]++;active=true}else active=false
   old=next
 }
 assert.equal(counts.length,3)
 const v=[0,1].map(d=>2*sum(arcs.map((a,i)=>a.e[d]*counts[i]))/(360*3*S))
 return {counts,v:clip(v)}
}
function store(b,w){
 const beta=Math.acos(Math.min(1,Math.hypot(...w)/R)),ang=Math.atan2(w[1],w[0])
 return [b,...[-1,1].map(z=>{const c=P.copy(b);P.transform(c,'turn',ang+z*beta);return c})]
}
function readLocal([b,c,d]){
 const y=P.angle(b)
 const p=unit(P.angle(c)-y),q=unit(P.angle(d)-y)
 return p.map((x,i)=>R*(x+q[i])/2)
}
function alone(cells){
 for(let j=0;j<4096;j++)for(const s of cells)free(s,'Z')
 assert(cells.every(s=>s.m===0))
 return readLocal(cells)
}
export function copySchedule(w,h){
 const plan=schedule(w),initial=[states[0][h%4],states[1][(h>>2)%4]]
 const steps=list(360,i=>({i,enabled:routeAt(plan,(i+.5)/360)>=0}))
 const {b,rows}=write(initial,config,{steps,stop:360},0,true)
 const {counts,v}=observe(initial[1],[...rows.slice(1).map(({b})=>({v:b.v,z:b.z,h:b.h})),b])
 assert.equal(sum(counts),steps.filter(s=>s.enabled).length)
 const cells=store(b,v),now=readLocal(cells),held=alone(cells)
 assert(dist(v,held)<1e-10)
 return {counts,v,now,held}
}
