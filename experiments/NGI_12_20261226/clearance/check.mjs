// Independent from the study's interval enumerator. Use the 043 mesh itself.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {frame,finiteMargin,turn} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
const local=f=>new URL(f,import.meta.url)
const {shell,faces}=JSON.parse(readFileSync(local('../../../notebook/043_Monster_Cube/geometry.json')))
const {panels}=frame({vertices:shell,faces})
const {cos,sin,tan,abs,acos,atan,atan2,sqrt,hypot,max,min}=Math
const rad=Math.PI/180, d=sqrt(3)/6, a=(sqrt(2)-1)/2, r=hypot(a,d), R=2*d
const alpha=atan(a/d)/rad, phi=60-alpha, beta=acos(sqrt(3)*a)/rad-30
const fold=(x,p=360)=>x-p*Math.floor(x/p+.5)
const dot=(n,v)=>n[0]*v[0]+n[1]*v[1]+n[2]*v[2]
const mul=(v,s)=>v.map(t=>t*s)
const near=(x,y,tol=2e-12)=>assert(abs(x-y)<tol,`${x} versus ${y}`)
const cap=t=>1/(2*cos(rad*(60-abs(fold(t,120)))))
const classes=shell.map(v=>{
  const az=atan2(v[1],v[0])/rad, i=(Math.round((az-90)/120)+3)%3
  const off=fold(az-90-120*i), t=Math.round(off/phi)
  near(t*phi,off)
  near(hypot(...v)**2,d*d+.25+a*a)
  near(hypot(v[0],v[1]),t?r:R)
  near(abs(v[2]),t?.5:a)
  return {i,t,h:Math.sign(v[2])}
})
const seams=Array.from({length:3},(_,j)=>classes.flatMap(({i,t},k)=>i===j&&!t?[k]:[]))
assert.deepEqual(seams,[[0,7],[3,4],[10,11]])
for(let i=0;i<3;i++){
  const adjacent=new Set(seams[i])
  for(const face of faces) for(let k=0;k<8;k++) if(seams[i].includes(face[k])){
    adjacent.add(face[(k+1)%8]); adjacent.add(face[(k+7)%8])
  }
  assert.deepEqual([...adjacent].sort((x,y)=>x-y),classes.flatMap((c,k)=>c.i===i?[k]:[]))
}

const scales=[.78,.84,.99], steps=7200
const bounds=scales.map(s=>{
  const limit=60-acos(.5/s)/rad
  return {s,limit,strictFraction:limit/60,scaledGap:(1-s)*d,minimumRatio:s/2}
})
let maxCapError=0, maxGapError=0, nTipTests=0, nContacts=0, nCuts=0
const tolerance=1e-11
function checkFaces(angle){
  const moved=shell.map(v=>turn(v,angle))
  const j=Math.floor(angle/120), b=angle-120*j, aligned=min(b,120-b)<1e-9
  const value=cap(angle)
  for(const [k,panel] of panels.entries()){
    const p=moved.map(v=>dot(panel.n,v)), support=max(...p)
    const capMesh=panel.dist/support
    maxCapError=max(maxCapError,abs(capMesh-value))
    near(capMesh,value)
    const ids=p.flatMap((v,i)=>support-v<tolerance?[i]:[])
    if(aligned) assert.equal(ids.length,8)
    else assert.deepEqual(ids,seams[((k-j)%3+3)%3])
    for(const i of ids){
      const hit=mul(moved[i],value)
      assert(finiteMargin(panel,hit)>-tolerance)
      nTipTests++
      if(!aligned){
        const [nx,ny]=panel.n
        const fraction=.5+dot([-ny,nx,0],hit)
        near(fraction,.5+d*tan((b-60)*rad))
        near(abs(hit[2]),a*value)
      }
    }
    for(const s of scales){
      const gap=panel.dist-s*value*support
      near(gap,(1-s)*d)
      maxGapError=max(maxGapError,abs(gap-(1-s)*d))
      const g=panel.dist-s*support
      if(abs(g)<tolerance){
        assert.equal(ids.length,2)
        nContacts++
      } else if(g<0){
        // Directly intersect the three inner mid-plane segments with the
        // finite outer face. Verify both tips of the common vertical strip.
        let count=0
        for(let m=0;m<3;m++){
          const l=seams[m][0], h=seams[(m+1)%3][0]
          const lo=s*p[l]-panel.dist, hi=s*p[h]-panel.dist
          if(lo*hi>=0)continue
          const u=lo/(lo-hi)
          const hit=moved[l].map((x,j)=>s*((1-u)*x+u*moved[h][j]))
          for(const z of [-s*a,s*a]){
            hit[2]=z
            near(dot(panel.n,hit),panel.dist)
            assert(finiteMargin(panel,hit)>0)
          }
          count++
        }
        assert.equal(count,2)
        nCuts+=count
      }
    }
  }
  return moved
}
const windows=classes.flatMap((inner,i)=>classes.map((outer,j)=>{
  const same=inner.i===outer.i
  const center=120*(outer.i-inner.i)
  if(inner.h!==outer.h||!!inner.t!==!!outer.t)return {i,j,same,kind:'never',center,width:0}
  if(!inner.t)return {i,j,same,kind:'seam',center,width:2*beta}
  if(inner.t===outer.t)return {i,j,same,kind:'parallel',center,width:2*phi}
  return {i,j,same,kind:'opposed',center:center-inner.t*(phi+30),width:60}
}))
const summary=[true,false].map(same=>{
  const selected=windows.filter(v=>v.same===same)
  const kinds=Object.fromEntries(['seam','parallel','opposed','never'].map(k=>[k,selected.filter(v=>v.kind===k).length]))
  const degreePairs=selected.reduce((s,v)=>s+v.width,0)
  return {same,candidates:selected.length,kinds,degreePairs,mean:degreePairs/360,duty:degreePairs/(360*selected.length)}
})
near(summary[0].duty,summary[1].duty)
const distances=new Float64Array(324), row=new Float64Array(18), col=new Float64Array(18)
let nComparisons=0
const ties=[]
function verify(angle){
  const moved=checkFaces(angle)
  for(const c of scales){
    const s=cap(angle)*c
    row.fill(Infinity); col.fill(Infinity)
    for(let i=0;i<18;i++)for(let j=0;j<18;j++){
      const v=moved[i],w=shell[j]
      const dist=(s*v[0]-w[0])**2+(s*v[1]-w[1])**2+(s*v[2]-w[2])**2
      distances[18*i+j]=dist
      if(dist<row[i])row[i]=dist
      if(dist<col[j])col[j]=dist
    }
    const nrow=new Uint8Array(18), ncol=new Uint8Array(18)
    for(let m=0;m<windows.length;m++){
      const {i,j}=windows[m]
      if(distances[m]-row[i]<tolerance)nrow[i]++
      if(distances[m]-col[j]<tolerance)ncol[j]++
    }
    let unique=0,inclusive=0
    for(let m=0;m<windows.length;m++){
      const {i,j,width,center}=windows[m]
      const both=distances[m]-min(row[i],col[j])<tolerance
      const sole=both&&nrow[i]===1&&ncol[j]===1
      const slack=width/2-abs(fold(angle-center))
      assert.equal(both,width>0&&slack>=-tolerance)
      assert.equal(sole,width>0&&slack>tolerance)
      unique+=sole; inclusive+=both; nComparisons++
    }
    if(c===.84&&[phi,alpha,beta].includes(angle))ties.push({angle,unique,inclusive})
  }
}
for(let k=0;k<steps;k++) verify(360*k/steps)
for(let sector=-3;sector<=3;sector++)for(const sign of [-1,1])
  for(const b of [phi,alpha,beta,...bounds.map(v=>v.limit)])
    for(const offset of [-1e-5,0,1e-5])verify(120*sector+sign*b+offset)
assert.equal(nContacts,3*7*2*3)
const report={alpha,phi,beta,seams,bounds,summary,ties,
  checks:{steps,nTipTests,nContacts,nCuts,nComparisons,maxCapError,maxGapError}}
const result=JSON.stringify(report,null,2)+'\n'
if(process.argv.includes('--save'))writeFileSync(local('report.json'),result)
else assert.equal(readFileSync(local('report.json'),'utf8').replaceAll('\r',''),result)
console.log(result)
