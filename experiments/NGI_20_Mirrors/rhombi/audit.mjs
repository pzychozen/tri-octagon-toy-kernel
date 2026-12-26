// Offline 043 audit. This only reads the recorded shell and existing Lab math.
import {readFileSync, writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const here = f=>new URL(f,import.meta.url)
const base = here('../../../notebook/')
const get = f=>import(new URL('TriOcta_Lab/web/'+f+'.js',base))
const {frame,geometry,finiteMargin,wires,flags,links,arc,rad} = await get('cube-math')
const {lower,upper,tripleAngle,gate,intervals,supports} = await get('inner-gate')
const g=JSON.parse(readFileSync(new URL('043_Monster_Cube/geometry.json',base)))
const F=frame({vertices:g.shell,faces:g.faces}), d=F.d
const mul=(p,k)=>p.map(x=>x*k), sub=(p,q)=>p.map((x,i)=>x-q[i])
const dot=(p,q)=>p.reduce((s,x,i)=>s+x*q[i],0), len=p=>Math.hypot(...p)
const eq=(x,y)=>assert(Math.abs(x-y)<1e-10, x+' != '+y)
const sign=(v,i)=>1-2*((v>>i)&1), key=(i,j)=>i<j?i+'-'+j:j+'-'+i
const tips = (v,i)=>8+2*i+((v>>i)&1)
const faces=wires.map(([v,w])=>{
  const t=[0,1,2].filter(i=>sign(v,i)===sign(w,i)).map(i=>tips(v,i))
  const pair=links.filter(([id])=>key(flags[id].v,flags[id].end)===key(v,w))
  assert.equal(pair.length,1)
  return {v,w,ids:[v,t[0],w,t[1]],pair:pair[0]}
})
const edges=new Set(faces.flatMap(f=>f.ids.map((i,j)=>key(i,f.ids[(j+1)%4]))))
assert.equal(faces.length,12)
assert.equal(edges.size,24)
function vertices(L){
  return L.points.concat(L.axes.flatMap(e=>[1,-1].map(k=>mul(e,k*2*L.r/Math.sqrt(3)))))
}
function top(P){
  const collapse = P.map(p=>P.findIndex(q=>len(sub(p,q).slice(0,2))<1e-10))
  const projected=ee=>ee.map(([a,b])=>key(collapse[a],collapse[b]))
  const cube=projected(wires)
  const rh=projected([...edges].map(e=>e.split('-').map(Number)))
  const visible=rh.filter(e=>{const [i,j]=e.split('-');return i!==j})
  assert.equal(new Set(cube).size,12)
  assert.equal(visible.length,18)
  assert.deepEqual(new Set(visible),new Set(cube))
  for(const e of cube)assert.equal(visible.filter(k=>k===e).length,e.startsWith('0-')?1:2)
}
function contact(P,panel,flush){
  const dist=P.map(v=>dot(v,panel.n))
  eq(Math.max(...dist),d)
  const active=dist.flatMap((x,i)=>Math.abs(x-d)<1e-10?[i]:[])
  assert.equal(active.length,flush?4:2)
  if(flush){
    const f=faces.find(f=>f.ids.every(i=>active.includes(i)))
    assert(f)
    const c=P[active[0]].map((_,k)=>active.reduce((s,i)=>s+P[i][k]/4,0))
    eq(len(sub(c,mul(panel.n,d))),0)
    eq(len(sub(P[f.ids[1]],P[f.ids[3]]))/len(sub(P[f.v],P[f.w])),Math.SQRT2)
  }else{
    assert(edges.has(key(...active)))
    eq(len(sub(P[active[0]],P[active[1]]).slice(0,2)),0)
  }
  return Math.min(...active.map(i=>finiteMargin(panel,P[i])))
}
// Support of the filled 2-cap patch. An interior stationary maximum has
// direction n. Every other maximum occurs on one of its two existing arcs.
function patches(L,panel,arcs){
  const u=L.axes.map(e=>dot(e,panel.n))
  return faces.map(({v,w,pair})=>{
    const inside=[0,1,2].every(i=>sign(v,i)!==sign(w,i)||sign(v,i)*u[i]>=1/Math.sqrt(3)-1e-13)
    const gap=Math.max(...pair.map(i=>arcs[i].gap),inside?L.r-panel.dist:-Infinity)
    return {name:key(v,w),gap,active:gap>1e-12,rims:pair.filter(i=>arcs[i].active)}
  })
}
const angle=t=>Math.abs((t+30)%60-30)
function patchGap(s,t){
  const a=angle(t)
  return a>=15?s*Math.sqrt(6)/8/Math.cos(a*rad)-d:Math.max(...supports(s,t))
}
const onset=Math.sqrt(2/3),join=(1+Math.sqrt(3))/3
const entry=s=>s<=onset?null:s<join?Math.acos(Math.min(1,3*s/Math.sqrt(8)))/rad:intervals(s).entry
let edgeCount=0,faceCount=0,margin=Infinity, supportCount=0, rootMin=Infinity, maxDistinct=0,nestedClearance=Infinity
const scales=[.78,onset,.82,lower,.84,.9,join,.94,upper,.97,.99]
for(let k=0;k<3600;k++){
  const t=k/10,flush=k%600===300
  const L=geometry(F,'contact',.84,t).layers[0],P=vertices(L)
  const nested=vertices(geometry(F,'nested',.84,t).layers[0])
  top(P)
  for(const panel of F.panels){
    margin=Math.min(margin,contact(P,panel,flush))
    nestedClearance=Math.min(nestedClearance,.84*d-Math.max(...nested.map(v=>dot(panel.n,v))))
    flush?faceCount++:edgeCount++
  }
  if(k%5===0)for(const s of scales){
    const {inner,panels}=gate(F,s,t)
    for(const p of panels){
      const a=patches(inner,F.panels[p.panel],p.arcs)
      eq(Math.max(...a.map(v=>v.gap)),patchGap(s,t))
      const active=a.filter(v=>v.active)
      assert.equal(a.reduce((n,h)=>n+h.rims.length,0),p.count)
      assert.equal(p.roots,2*p.count)
      maxDistinct=Math.max(maxDistinct,active.length)
      for(const q of p.arcs)for(const cut of q.cuts){
        assert(cut.margin>0)
        rootMin=Math.min(rootMin,cut.margin)
      }
      supportCount++
    }
  }
}
assert.equal(maxDistinct,2)
assert.equal(faceCount,18)
assert(margin>=.5-d-1e-10)
eq(nestedClearance,.84*d*(1-2*Math.SQRT2/3))
eq(patchGap(onset,30),0)
for(const s of scales)if(s>onset&&s<=upper)eq(patchGap(s,entry(s)),0)
// Confirm all 24 boundary projections lie on the corresponding finite rhombus.
const L=geometry(F,'contact',.84,30).layers[0],a=L.r/Math.sqrt(3)
for(const f of faces)for(const id of f.pair)for(let k=0;k<=100;k++){
  const y=arc(L,flags[id],k/100)
  const [x,b]=f.ids.filter(i=>i>=8).map(i=>dot(y,L.axes[(i-8)>>1])*(i%2?-1:1))
  const z=dot(y,L.axes[Math.log2(f.v^f.w)])
  assert((Math.abs(x-b)/2+Math.abs(z))/a<=1+1e-10)
  eq(Math.abs(x-b),Math.sqrt(2*a*a-z*z)-a)
}
const cases=[]
for(const [s,t] of [[.78,30],[onset,30],[.82,30],[lower,30],[.84,28],[.84,28.5],[.84,30],[.84,31.5],[.84,32],[.97,0],[.99,tripleAngle]]){
  const r=gate(F,s,t), panel=r.panels[0], active=patches(r.inner,F.panels[0],panel.arcs).filter(v=>v.active)
  cases.push({s,t,flags:panel.active,roots:panel.roots,patches:active.map(p=>p.name),arcGap:panel.peak,patchGap:patchGap(s,t)})
}
assert.deepEqual(cases[2].flags,[])
assert.deepEqual(cases[2].patches,['2-6'])
assert.deepEqual(cases[6].flags,[2,14])
assert.equal(cases.at(-1).flags.length,3)
const sweep=scales.map(s=>{
  const x=intervals(s),p=entry(s)
  return {s,arcEntry:x.entry,patchEntry:p,arcDuty:x.coverage,patchDuty:p===null?0:1-p/30}
})
const result={edgeCount,faceCount,margin,nestedClearance,supportCount,maxDistinct,rootMin,cases,sweep}
const file=here('checks.json')
if(process.argv.includes('--write'))writeFileSync(file,JSON.stringify(result,null,2)+'\n')
else assert.deepEqual(JSON.parse(readFileSync(file)),result)
console.log({edgeCount,faceCount,margin,supportCount,maxDistinct,rootMin},sweep[4],cases.at(-1))
