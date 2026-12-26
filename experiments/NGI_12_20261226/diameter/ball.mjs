import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
const asset = new URL('../../../notebook/043_Monster_Cube/geometry.json', import.meta.url)
const src = readFileSync(asset)
const {shell:V,faces,N} = JSON.parse(src)
const range = n => Array.from({length:n},(_,i)=>i)
const ids = range(37), PI = Math.PI, rad = PI/180, height = Math.sqrt(3)/6
const dot = (a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const rotate = ([x,y,z],a,s=1)=>[s*(x*Math.cos(a)-y*Math.sin(a)),s*(y*Math.cos(a)+x*Math.sin(a)),s*z]
const adj=range(18).map(()=>new Set()), seams=[]
for (const f of faces) for (const [i,u] of f.entries()) {
  const v = f[(i+1)%8]
  if (adj[u].has(v)) seams.push(new Set([u,v]))
  adj[u].add(v);adj[v].add(u)
}
for(const g of seams) for(const u of [...g]) for (const w of adj[u])g.add(w)
assert.deepEqual(seams.map(g=>g.size),[6,6,6])
assert.equal(new Set(seams.flatMap(g=>[...g])).size,18)
const group = i=>seams.findIndex(g=>g.has(i%18))
const pairs=[]
for(const i of ids) for(const j of ids) if(i<j){
 const type = j===36 ? 'center' : (i>=18)===(j>=18) ? 'intra' : group(i)===group(j)?'same':'different'
 const panel = type==='intra' && adj[i%18].has(j%18)
 pairs.push({i,j,type,panel})
}
const categories=['different','same','intra','center','panel','all']
const members = Object.fromEntries(categories.map(c=>[c, pairs.filter(p=>p.type===c||c==='all'||(c==='panel'&&p.panel))]))
assert.deepEqual(categories.map(c=>members[c].length),[216,108,306,36,42,666])
function pose(b,angle,common=0,magnification=1) {
 const inner=V.map(v=>rotate(v,angle))
 const support=Math.max(...N.map(n=>Math.max(...inner.map(p=>dot(p,n)))))
 const s=b*height/support
 return [...V,...inner.map(p=>p.map(x=>x*s)),[0,0,0]].map(p=>rotate(p,common,magnification))
}
function clearance(P,{i,j}){
 const [x,y,z]=P[i],[u,v,w]=P[j]
 let m=Infinity
 for(let k=0;k<37;k++)if(k!==i&&k!==j){
   const a=P[k]
   const d=(x-a[0])*(u-a[0])+(y-a[1])*(v-a[1])+(z-a[2])*(w-a[2])
   if(d<m)m=d
 }
 return m
}
const state=(d,eps=1e-11)=>d < -eps ? -1 : d >eps ? 1 : 0
const graph=(P,eps)=>pairs.map(pair=>state(clearance(P,pair),eps))
// For t=tan(delta/2), delta within the current 60-degree sector, all
// coordinates have a common positive denominator D(t).
const limit=1/Math.sqrt(3)
function coefficients(b,sector) {
 const D = sector%2 ? [2,0,-2] : [1,2*Math.sqrt(3),-1]
 const outer=V.map(p=>p.map(q=>D.map(v=>q*v)))
 const inner=V.map(v=>{
  const [x,y,z]=rotate(v,sector*PI/3,b)
  return [[x,-2*y,-x],[y,2*x,-y],[z,0,z]]
 })
 return {D,P:[...outer,...inner,range(3).map(()=>[0,0,0])]}
}
const at=(c,t)=>c.reduceRight((a,v)=>a*t+v,0)
function witness(P,i,j,k) {
 const c=[0,0,0,0,0]
 for(let d=0;d<3;d++)for(let r=0;r<=2;r++)for(let q=0;q<=2;q++)
   c[r+q]+=(P[i][d][r]-P[k][d][r])*(P[j][d][q]-P[k][d][q])
 return c
}
function zeros(c) {
 const scale=Math.max(...c.map(x=>Math.abs(x)))
 if(scale<1e-13)return []
 while(c.length>1 && Math.abs(c.at(-1))<scale*1e-14)c.pop()
 if(c.length<2) return []
 if(c.length===2) {
  const t=-c[0]/c[1]
  return 0<t&&t<limit?[t]:[]
 }
 const breaks=[0,...zeros(c.slice(1).map((a,i)=>a*(i+1))),limit]
 const z=[]
 for(let i=1;i<breaks.length;i++){
  let l=breaks[i-1],r=breaks[i],u=at(c,l),v=at(c,r)
  if(Math.abs(u)<scale*1e-13 && i!==1) z.push(l)
  if(u*v>=0)continue
  for(let step=0;step<52;step++){
   const m=(l+r)/2
   if(at(c,m)*u<=0)r=m
   else l=m
  }
  z.push((l+r)/2)
 }
 return z
}
const distinct=a=>a.sort((x,y)=>x-y).filter((x,i,v)=>!i||x-v[i-1]>1e-10)
function trace(pair,sectors,eps) {
 const intervals=[]
 for(const [si,{D,P}] of sectors.entries()){
   const tests=ids.filter(k=>k!==pair.i&&k!==pair.j).map(k=>witness(P,pair.i,pair.j,k))
   const cuts=distinct([0,...tests.flatMap(c=>zeros([...c])),limit])
   const status=t=>state(Math.min(...tests.map(c=>at(c,t)))/at(D,t)**2,eps)
   const degree=t=>si*60+2*Math.atan(t)/rad
   for(let q=1;q<cuts.length;q++){
    const l=cuts[q-1],r=cuts[q]
    const mid=status((l+r)*.5),left=status(l)
    intervals.push({start:degree(l),stop:degree(r),left,mid})
   }
 }
 const switches=[],isolated=[]
 for(const [i,a] of intervals.entries()){
  const prev=intervals.at(i-1).mid
  if(prev!==a.mid){
    assert.equal(a.left,0)
    switches.push([a.start,a.mid])
  } else if(a.left!==prev) isolated.push([a.start,a.left])
 }
 const width=mid=>intervals.reduce((s,q)=>s+(q.mid===mid?q.stop-q.start:0),0)
 return {...pair,open:width(1),tie:width(0),switches,isolated,initial:intervals[0].left}
}
function summarize(rows) {
 const cuts=distinct([0,...rows.flatMap(p=>p.switches.map(a=>a[0])),360])
 const gauges=cuts.slice(1).map((x,i)=>(x+cuts[i])/2)
 const samples=gauges.map(deg=>rows.map(p=>{
  let m=p.switches.at(-1)?.[1]??p.initial
  for(const [a,v] of p.switches)if(a<=deg)m=v
  return m
 }))
 return categories.map(c=>{
  const group=members[c].map(p=>pairs.indexOf(p)),r=group.map(i=>rows[i])
  const rates=samples.map(g=>group.filter(i=>g[i]===1).length)
  const sum=k=>r.reduce((s,p)=>s+k(p),0)
  return {category:c,pairs:r.length,initial:sum(p=>+(p.initial===1)),ever:sum(p=>+(p.open>0)),always:sum(p=>+(p.open>=360-1e-8)),min:Math.min(...rates),max:Math.max(...rates),changes:sum(p=>p.switches.length),mean:sum(p=>p.open/360),duty:sum(p=>p.open/360)/r.length,tie:sum(p=>p.tie),isolated:sum(p=>p.isolated.length)}
 })
}
function compute(b,eps=1e-11){
 const sectors=range(6).map(k=>coefficients(b,k))
 for(const [i,{P,D}] of sectors.entries())for(const f of [0,.05,.32,.50,.98,1]){
  const t=f*limit,source=pose(b,i*PI/3+2*Math.atan(t))
  const make=P.map(p=>p.map(c=>at(c,t)/at(D,t)))
  for(const k of ids)assert(Math.hypot(...source[k].map((x,j)=>x-make[k][j]))<1e-14)
 }
 const rows=pairs.map(p=>trace(p,sectors,eps))
 return {b,rows,table:summarize(rows)}
}

// Witness bounds in the analytic classification explained in README.
const proof=(()=>{
 const [R,A,H,D,Ht]=[V[0][1],Math.abs(V[0][2]),Math.abs(V[1][0]),V[1][1],.5]
 const B=Ht-A,r=Math.hypot(D,H),J=R-D,W=2*A*A
 const beta=Math.atan2(H,D), cap=1/(Math.cos(beta)+Math.sqrt(3)*Math.sin(beta))
 const u=J*D-H*H,v=H*R
 const f0=u-B/2+W, fb=J*r-B/2+W*cap
 const convex=-J*r+W*cap*(8*cap*cap-1)
 assert(Math.abs(f0)<1e-15 && fb<-.0035 && convex>.017 && u>0 && v>0)
 const radius2=dot(V[0],V[0])
 for(const p of V)assert(Math.abs(dot(p,p)-radius2)<1e-15)
 const p=V[0],L=rotate(V[1],-PI/3),gap=(x,y)=>Math.hypot(...x.map((v,i)=>v-y[i]))
 const d0=Math.min(...V.slice(1).map(k=>gap(p,k)))
 assert(Math.abs(d0-2*A)<1e-15 && gap(p,L)<1.5*d0 && dot(p,L)>0)
 for(const k of V)assert(dot(p,rotate(k,-PI/3))<=dot(p,L)+1e-15)
 return {betaDegrees:beta/rad,minSeamDistance:d0,normalPoseGap:gap(p,L),f0,fb,convex}
})()

// Independent direct tests using the maximum over all 3x18 supports.
function audit(res) {
 const {b,rows,table}=res
 const n120=V.map(v=>{
   const u=rotate(v,120*rad)
   return V.findIndex(p=>Math.hypot(...p.map((x,j)=>x-u[j]))<1e-12)
 })
 assert.equal(new Set(n120).size,18)
 assert(n120.every((j,i)=>j>=0&&group(j)!==group(i)))
 const cross=rows.filter(p=>p.type==='same'||p.type==='different')
 const isEndpoint=i=>adj[i%18].size===3
 for(const p of cross) {
   const i=p.i,j=p.j-18
   const expected = V[i][2]*V[j][2]>0 && (isEndpoint(i)||!isEndpoint(j))
   assert.equal(p.open>0,expected)
   assert.equal(p.switches.length,expected?2:0)
   const shifted=cross.find(q=>q.i===i&&q.j===18+n120[j])
   assert(Math.abs(p.open-shifted.open)<1e-7)
   for(const [a,sign] of p.switches){
     const [other]=shifted.switches.find(s=>s[1]===sign)
     assert(Math.abs(Math.sin((a-120-other)*rad/2))<1e-8)
   }
 }
 assert.deepEqual(table.map(x=>x.ever),[84,42,54,18,42,198])
 assert(Math.abs(table[0].duty-table[1].duty)<1e-10)
 assert(rows.every(p=>p.tie===0&&!p.isolated.length))
 for(const p of rows.filter(p=>p.type==='center'))assert.equal(p.open>0,p.i>=18)
 // Direct root validation, including an independent evaluation of each side.
 const angles=distinct([0,...rows.flatMap(p=>p.switches.map(s=>s[0])),360])
 let maxError=0
 for(const p of rows)for(const [a,sign] of p.switches){
   const error=Math.abs(clearance(pose(b,a*rad),p))
   maxError=Math.max(error,maxError)
   assert(error<1e-12)
   for(const side of [-1,1]) assert.equal(state(clearance(pose(b,(a+side*1e-5)*rad),p),1e-12),side*sign)
 }
 const signAt=(p,a)=>{
   let m=p.switches.at(-1)?.[1]??p.initial
   for(const [s,v] of p.switches) if(s<a)m=v
   return m
 }
 for(let i=1;i<angles.length;i++){
   const a=(angles[i-1]+angles[i])/2
   const direct=graph(pose(b,a*rad))
   assert.deepEqual(direct,rows.map(p=>signAt(p,a)))
   assert.deepEqual(direct,graph(pose(b,a*rad,2.17,.64)))
 }
 const aligned=graph(pose(b,0))
 for(let k=0;k<360;k++){
   const shrink=Math.sqrt(Math.cos(((k+30)%60-30)*rad))
   assert.deepEqual(graph(pose(b,0,k*rad,shrink)),aligned)
 }
 // Estimate discretization loss. Keep first and last adjacent on the circle.
 const grid=[]
 for(const step of [30,10,1,.1])for(const offset of [0,.5]){
   let changes=0,diffs=0,sames=0,count=0,missing=0
   const frames=Math.round(360/step),seen=new Set()
   let first,prev
   for(let k=0;k<frames;k++){
     const a=step*(k+offset)
     const g=graph(pose(b,a*rad))
     if(!k)first=g
     for(let i=0;i<666;i++){
       if(g[i]===1){
         count++;seen.add(i)
         if(rows[i].type==='different')diffs++
         if(rows[i].type==='same')sames++
       }
       if(g[i]!==signAt(rows[i],a))missing++
       if(k&&g[i]!==prev[i])changes++
     }
     prev=g
   }
   assert.equal(missing,0)
   for(let i=0;i<666;i++)if(prev[i]!==first[i])changes++
   assert.equal(diffs,2*sames)
   grid.push({b,stepDeg:step,offsetDeg:offset*step,frames,ever:seen.size,changes,mean:count/frames})
 }
 const role=Object.fromEntries(['EE','ER','RE','RR'].map(key=>{
   const chosen=cross.filter(p=>V[p.i][2]*V[p.j-18][2]>0 && (isEndpoint(p.i)?'E':'R')+(isEndpoint(p.j)?'E':'R')===key)
   return [key,{pairs:chosen.length,widthsDeg:distinct(chosen.map(p=>p.open)).map(x=>+x.toFixed(8))}]
 }))
 return {b,table,role,grid,events:angles.length-2,maxError,
   apertures:rows.map(({i,j,type,panel,open,initial,switches})=>({b,i,j,type,panel,open,initial,switches:switches.map(([a,v])=>a.toFixed(10)+(v>0?' +':' -')).join(' | ')}))}
}
const results=[.78,.84,.99].map(b=>audit(compute(b)))
const csv=rows=>[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(row=>row.map(x=>typeof x==='number'?+x.toFixed(10):x).join(',')).join('\n')+'\n'
const summary=results.map(({b,role,events,maxError})=>({b,role,events,maxError}))
const files={
 'table.csv':csv(results.flatMap(({b,table})=>table.map(row=>({b,...row})))),
 'pairs.csv':csv(results.flatMap(r=>r.apertures)),
 'grid.csv':csv(results.flatMap(r=>r.grid)),
 'audit.json':JSON.stringify({proof,sourceSHA256:createHash('sha256').update(src).digest('hex'),summary},null,2)+'\n'
}
for(const [name,content] of Object.entries(files)){
 const file=new URL(name, import.meta.url)
 if(process.argv.includes('--write')) writeFileSync(file,content)
 else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),content)
}
console.log('Verified',results.length,'scale paths,',results.length*666,'pair histories,',results.reduce((s,r)=>s+r.table.at(-1).changes,0),'root transitions.')
