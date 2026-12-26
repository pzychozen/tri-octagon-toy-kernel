import {G,hash,raw,csv,json} from './common.mjs'
import assert from 'node:assert/strict'
const {ids,keys,plus,V,group,seams,edges,D,turn,d2,rad,mod,dot,sub,unpack,delta,nearest,norm2,sites,N}=G
assert.deepEqual([...new Set(G.groups.flat())].sort((a,b)=>a-b),ids)
assert.equal(edges.length,21)
assert.equal(seams.length,3)
const R2=D**2+.25+((Math.SQRT2-1)/2)**2
assert(V.every((p,i)=>Math.abs(norm2(p)-R2)<1e-15&&group[plus[i]]===(1+group[i])%3))
// Solve every row and column comparison v_i · R(t) v_j >= v_k · R(t) v_l.
// Intersect on the full circle by classifying intervals between equality roots.
function roots(x,y){
 const [a,b,c]=x,[d,e,f]=y
 const X=a*d+b*e,Y=b*d-a*e,Z=c*f,L=Math.hypot(X,Y)
 if(L<1e-14||Math.abs(Z)>L+1e-12)return []
 const p=Math.atan2(Y,X)/rad,half=Math.acos(Math.max(-1,Math.min(1,-Z/L)))/rad
 return [mod(p-half),mod(p+half)]
}
function solve(k){
 const [i,j]=unpack(k),rules=[]
 for(const u of ids){
   if(i!==u)rules.push([sub(V[i],V[u]),V[j]])
   if(j!==u)rules.push([V[i],sub(V[j],V[u])])
 }
 const all=[0,...rules.flatMap(([x,y])=>roots(x,y)).filter(x=>x>1e-8&&x<360-1e-8),360].sort((a,b)=>a-b)
 const r=all.filter((x,p)=>!p||x-all[p-1]>1e-8)
 const ok=t=>rules.every(([x,y])=>dot(x,turn(y,t))>=-1e-12)
 const spans=[]
 for(let p=1;p<r.length;p++){
  const l=r[p-1],h=r[p]
  if(ok((l+h)/2)){
    if(spans.at(-1)?.[1]===l)spans.at(-1)[1]=h
    else spans.push([l,h])
  }
 }
 for(const t of r)if(ok(t))assert(spans.some(([a,b])=>a<=t&&t<=b),'isolated contact')
 if(spans.length===2&&spans[0][0]===0&&spans[1][1]===360){
   const [a,b]=spans;spans.splice(0,2,[b[0]-360,a[1]])
 }
 assert(spans.length<=1)
 const [start,end]=spans[0]??[0,0],span=end-start
 const kind=i=>Math.abs(V[i][2])<.3?'seam':'rim'
 const type=kind(i)+'-'+kind(j)
 return {k,outer:i,inner:j,offset:delta[k],different:+!!delta[k],type,sameHeight:+(V[i][2]===V[j][2]),open:+(span>0),start:mod(start),end:mod(end),center:mod((end+start)/2),span,duty:span/360}
}
const rows=keys.map(solve),cut=rows.filter(r=>r.open)
const equal=(a,b)=>Math.abs(a-b)<1e-8
for(const r of rows){
 assert.equal(r.open,r.sameHeight)
 const q=rows[18*plus[r.outer]+r.inner]
 assert(equal(r.span,q.span))
 if(r.open)assert(equal(mod(r.center+120-q.center+180),180))
}
const changes=[...new Set(cut.flatMap(r=>[r.start,r.end]).map(x=>Number(x.toFixed(9))))].sort((a,b)=>a-b)
const expected=t=>cut.filter(r=>Math.abs(mod(t-r.center+180)-180)<r.span/2+1e-8).map(r=>r.k)
const count=t=>[0,1,2].map(o=>expected(t).filter(k=>delta[k]===o).length)
const events=changes.map((t,i)=>{
 const next=changes[i+1]??changes[0]+360
 const exact=expected(t)
 const [same,positive,negative]=count((next+t)/2)
 // Recover tie count at a boundary using unrounded roots.
 const root=cut.flatMap(r=>[r.start,r.end]).find(x=>equal(x,t))
 assert.deepEqual(nearest(root).top,expected(root))
 return {angle:t,next,atTie:exact.length,between:same+positive+negative,same,positive,negative}
})
let checks=0
for(const c of [.78,.84,.99])for(let n=0;n<3600;n++){
 const t=(n+.37)/10,p=sites(t,c)
 assert(Math.abs(Math.max(...N.flatMap(u=>p.slice(18,36).map(v=>dot(u,v))))-D*c)<1e-14)
 assert.deepEqual(nearest(t,c,.93).top,expected(t));checks++
}
const strata=[0,1,2].map(o=>{
 const a=rows.filter(r=>r.offset===o)
 return {offset:o,n:a.length,ever:a.filter(r=>r.open).length,duty:a.reduce((s,r)=>s+r.duty,0)/a.length}
})
assert(strata.every(s=>s.n===108&&s.ever===30&&equal(s.duty,strata[0].duty)))
const stats={sourceSha256:hash(raw),groups:G.groups,plus,R2,checks,events:events.length,strata,active:cut.length,mean:cut.reduce((s,r)=>s+r.duty,0)}
csv('windows',rows);csv('boundary',events);json('nearest',stats)
console.log(stats,rows[54],events.slice(0,6))
