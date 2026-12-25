import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {spawnSync} from 'node:child_process'
import {mesh} from '../web/atlas-mesh.js'
import {instruments,branchSet,h1,splaySpectrum,compareTips} from '../web/atlas-research.js'
import {pin} from '../web/atlas-sources.js'
import {instruments as srg} from '../web/atlas-srg.js'
import {instruments as papers} from '../web/atlas-papers.js'
import {instruments as desktop} from '../web/atlas-desktop.js'
import {instruments as cover} from '../web/atlas-cover.js'
const all=[...instruments,...srg,...papers,...desktop,...cover]
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)))
const idx=read('../web/atlas-data.json'),ref=read('../../043_Monster_Cube/geometry.json')
assert.equal(idx.pin,pin)
assert.equal(new Set(all.map(a=>a.id)).size,14)
assert.equal(idx.locations.length,4468)
assert.equal(idx.displays.length,idx.summary.distinct_normalized_displays)
assert.equal(idx.displays.reduce((s,[,rs])=>s+rs.length,0),idx.summary.candidate_displays)
assert(idx.displays.every(([body])=>body.length<2000&&!body.includes('\\begin{document}')))
const paths=new Set(idx.files.map(f=>f[0]))
for(const [i,n] of idx.locations)assert(idx.files[i][2]&&n>0)
for(const [, , , ,refs] of idx.claims)assert(refs.every(([i,n])=>idx.files[i][2]&&n>=1))
const init=t=>Object.fromEntries(t.controls.map(c=>[c.key,c.value]))
let configs=0,presets=0,links=0
for(const t of all){
  for(const s of t.sources){assert(paths.has(s.path),s.path);links++}
  presets+=t.presets.length
  const tests=[{},...t.presets.map(q=>q.values),...t.controls.flatMap(c=>(c.options?Object.keys(c.options):[c.min,c.max]).map(x=>({[c.key]:x})))]
  for(const field of ['min','max'])tests.push(Object.fromEntries(t.controls.filter(c=>!c.options).map(c=>[c.key,c[field]])))
  for(const q of tests){
    const p={...init(t),...q},result=t.compute(Object.freeze(p)),tag=t.id+' '+JSON.stringify(q)
    assert(result.metrics.length>=3&&result.plots.length===2,tag)
    assert(!/NaN|undefined/.test(JSON.stringify(result.metrics)),tag)
    for(const plot of result.plots){
      for(const s of plot.series){
        assert.equal(s.x.length,s.y.length,tag+' · '+s.name)
        assert(s.x.every(Number.isFinite)&&s.y.every(z=>z===null||Number.isFinite(z)),tag)
      }
    }
    JSON.stringify(result,(k,v)=>{if(typeof v==='number')assert(Number.isFinite(v),tag+' export '+k);return v})
    configs++
  }
}
console.log('Instruments',all.length,'presets',presets,'configurations',configs,'citations',links)
const near=(a,b,t=2e-12)=>assert(Math.abs(a-b)<t,a+' vs '+b)
const dist=(x,y)=>Math.hypot(...x.map((v,j)=>v-y[j]))
assert.deepEqual(ref.faces,mesh.panels)
mesh.vertices.forEach((p,i)=>near(dist(p,ref.shell[i]),0))
for(const [id,f] of Object.entries(mesh.fixed)){
  const z=branchSet(id,0,3.14)
  near(z.ell,f.ell_over_w);near(z.R,f.R_over_w);near(z.C,f.C_over_w)
  assert.equal(new Set(z.branches.map(b=>b.label)).size,42)
  for(const b of z.branches){
    near(Math.hypot(...b.point),z.R);near(Math.hypot(...b.scaled),3.14*z.R)
    near(dist(mesh.vertices[b.endpoint],b.point),z.ell)
    if(!z.event)assert.equal(b.dot,null)
    else near(dist(b.point,z.event.corners[Number(b.dot.split(':P')[1])-1]),0)
  }
  if(z.event){
    const {nodes,edges,corners,faces,hullEdges}=z.event
    const rank=edges.length-nodes.length+1
    assert.equal(rank,{original:4,A:28,B:52}[id])
    assert.equal(2,corners.length-hullEdges+faces.length)
    const links=new Set([0])
    for(let i=0;i<nodes.length;i++)for(const [a,b] of edges)if(links.has(a)||links.has(b)){links.add(a);links.add(b)}
    assert.equal(links.size,nodes.length)
  }
}
assert.equal(branchSet('manual',1,1).event,null);assert.equal(branchSet('manual',0,1).event,null)
assert.throws(()=>branchSet('A',0,0));assert.throws(()=>branchSet('manual',-1,1))
if(process.argv[2]){
  const source=(path,hash)=>{
    const p=spawnSync('git',['-C',process.argv[2],'show',pin+':'+path],{maxBuffer:2**22,windowsHide:true})
    assert.equal(p.status,0);assert.equal(createHash('sha256').update(p.stdout).digest('hex'),hash)
    return JSON.parse(p.stdout)
  }
  const b=source(mesh.boundarySource,mesh.boundaryHash)
  const f=source(mesh.crystalSource,mesh.crystalHash)
  assert.deepEqual(f.F_plus,mesh.plus);assert.deepEqual(f.F_minus_in_common_labels,mesh.minus)
  for(const e of b.presets){
    const z=branchSet(e.id,0,1)
    assert.equal(z.branches.length,e.points?.length??42)
    if(z.event)for(const group of b.events[e.id].groups)for(const name of group.branches)
      near(dist(z.branches.find(a=>a.label===name).point,group.coordinates),0)
  }
}
const [xtal,spheres,clock,linear,face]=instruments
let sections=0
const a=(1-Math.SQRT1_2)/2
for(const hand of ['plus','minus'])for(const u of [0,.1,.4,.8,1/(3*(Math.SQRT2-1)),.9,1])for(const level of [0,.03,.25,.4,.5,.97,1]){
  const {pts,faces,cross,scaffold,gap,angle}=xtal.compute({...init(xtal),u,level,hand}).geometry
  near(gap,2*level*(1-level))
  const mid=(1-2*level)*(Math.SQRT2-1)/2
  for(const p of cross)near(p[2],mid)
  // Each actual band triangle cuts one straight section segment.
  if(level>0&&level<1){
    const cuts=[]
    for(const f of faces.slice(0,12)){
      const edges=f.flatMap((j,i)=>{
        const x=pts[j],y=pts[f[(i+1)%3]]
        if((x[2]-mid)*(y[2]-mid)>=0)return []
        const alpha=(mid-x[2])/(y[2]-x[2])
        return [x.map((v,k)=>v+alpha*(y[k]-v))]
      })
      assert.equal(edges.length,2)
      const [j,k]=edges.map(p=>cross.findIndex(q=>dist(p,q)<1e-12))
      assert(j>=0&&k>=0&&[1,11].includes(Math.abs(j-k)))
      cuts.push([j,k].sort((x,y)=>x-y).join('-'))
    }
    assert.equal(new Set(cuts).size,12);sections++
  }
  if(Math.abs(Math.abs(angle)-30)<1e-10)scaffold.forEach(([x,y],i)=>{
    const [u,v]=cross[2*(hand==='plus'?i:(6-i)%6)],theta=i*Math.PI/3-Math.PI/2
    near(x*x+y*y,u*u+v*v)
    near((x+u)*Math.cos(theta)+(y+v)*Math.sin(theta),2*a)
    near((x+u)*Math.sin(theta)-(y+v)*Math.cos(theta),0)
  })
}
const tie=compareTips(1/(3*(Math.SQRT2-1)))
for(const p of tie.tips){near(p.xyGap,0);near(p.height,.5+p.sign*Math.SQRT2/12)}
assert(Math.max(...compareTips(1).tips.map(p=>p.xyGap))>.01)
for(const b of [-180,16,90,120])for(const phi of [-170,0,90])for(const op of ['vertical','horizontal','swap','none'])for(const target of ['A','B','C']){
  const {base,out,error}=face.compute({...init(face),b,phi,target,op}).vectors
  near(error,0)
  out.forEach((x,i)=>near(x,base[op==='swap'||op==='vertical'?2-i:i]*(['swap','horizontal'].includes(op)?-1:1)))
}
const A=h1({...init(clock),rho:.21,k:0}),B=h1({...init(clock),rho:.21,k:8})
near(A.M,B.M);assert(A.M>0&&A.low<0&&B.low>0&&A.exit!==null&&B.exit===null)
console.log(sections,'independent mesh sections. XY residual',Math.max(...tie.tips.map(p=>p.xyGap)),'clock m and minima',A.M,A.low,B.low)
for(const p of clock.presets){
  const cfg={...init(clock),...p.values},lo=h1(cfg),hi=h1(cfg,4096)
  near(lo.low,hi.low,1e-9);assert(lo.error<1e-9)
  for(const [j,rho] of lo.sections)near(-(1+cfg.k)*Math.log1p(-rho)-cfg.k*rho,lo.f0+j*lo.M,2e-11)
}
const S=splaySpectrum(init(linear))
near(S.threshold,4*Math.sqrt(14));near(S.critical,1.5*Math.sqrt(14));near(S.at(S.threshold)[0],0)
assert(S.at(14.9)[0]<0&&S.at(15.05)[0]>0)
assert.equal(splaySpectrum({...init(linear),K:0}).threshold,null)
console.log('Atlas checks passed')
