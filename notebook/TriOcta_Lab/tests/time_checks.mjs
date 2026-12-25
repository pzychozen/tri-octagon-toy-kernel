// Offline consistency checks against the independent Python notebook.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {grid,ref,cases,pair,names,cell,bands,node,smooth,rate,geometry,trajectory,invariant,TAU} from '../web/time-math.js'
import {lockPoint} from '../web/flow-math.js'
const data=file=>readFileSync(new URL('../../035_Time_Induced_Symmetry/'+file+'.csv',import.meta.url),'utf8').trim().split(/\r?\n/).slice(1).map(s=>s.split(','))
const close=(x,y,e=1e-9)=>assert(Math.abs(x-y)<=e*Math.max(1,Math.abs(y)),String(x)+' vs '+y)
const series=Object.keys(names).map(k=>pair(ref,k))
const a=series[0]
assert.deepEqual(a.ev,{peak:72,phase:71,reverse:89,clip:102,recover:102,equal:102})
assert.deepEqual(series.map(v=>v.ev.peak),[72,101,0,5])
assert(a.gain.slice(102).every(x=>x===0))
assert(series[1].gap.every(x=>x===0))
assert(series[1].fc.every((x,i)=>x===a.fc[i]))
const aligned=pair({...ref,aligned:true},'accum')
close(aligned.gain[aligned.ev.peak],2.127886,1e-6)
for(const row of data('burst')){
  const [t,minus,center,plus,...rest]=row.map(Number)
  for(const [s,v] of [[a.minus,minus],[a.center,center],[a.plus,plus],[a.fc,rest[4]],[a.gap,rest[5]],[a.tick,rest[7]]])close(s[t],v,1e-10)
  series.forEach((s,i)=>close(s.gain[t],rest[i],1e-7))
}
for(const [i,row] of data('precision').entries()){
  const [rows,r,j,k,w,gain,peak,minus,plus,clip,equal]=row.map(Number)
  const p=cases[[0,2,3,4][i]][1],q=pair(p,'offset')
  assert.deepEqual(node({...grid,rows},r,j),{k:p.k,w:p.w})
  close(k,p.k,1e-15);close(w,p.w,1e-15)
  const fast=cell(p)
  close(fast.gain,gain,1e-7)
  close(q.minus[peak],minus,1e-8);close(q.plus[peak],plus,1e-8)
  assert.equal(fast.gain,q.gain[peak])
  for(const z of [fast,q.ev])assert.deepEqual([z.peak,z.clip,z.equal],[peak,clip,equal])
}
close(cell(cases[1][1]).gain,60.63488622)
for(const [rows,path] of [[24,'gain_grid'],[369,'refined_scan']]){
  const g={...grid,rows}
  let maxError=0,peakDiff=0,clipDiff=0,equalDiff=0
  const cells=data(path).map((line,n)=>{
    const [k,w,gain,peak,clip,equal]=line.map(Number)
    const actual=cell({...ref,...node(g,Math.floor(n/24),n%24)})
    close(k,actual.k,1e-14);close(w,actual.w,1e-14)
    maxError=Math.max(maxError,Math.abs(gain-actual.gain)/gain)
    if(actual.peak!==peak)peakDiff++
    if((actual.clip??-1)!==clip)clipDiff++
    if((actual.equal??-1)!==equal)equalDiff++
    return actual
  })
  assert.equal(cells.length,rows*24)
  console.log(path,{maxError,peakDiff,clipDiff,equalDiff})
  assert(maxError<1e-6)
  assert.equal(peakDiff,0)
  for(const threshold of [10,30,100]){
    const hit=bands(cells,g,threshold)
    const reference=data('boundaries').filter(([n,x])=>+n===rows&&+x===threshold)
    assert.equal(reference.length,24)
    hit.forEach((spans,j)=>{
      const k=reference[j][3]
      if(!k)assert.equal(spans.length,0)
      else close(cells[spans[0][0]*24+j].k,+k)
      for(let i=0;i<rows;i++)assert.equal(cells[i*24+j].gain>=threshold,spans.some(([a,b])=>a<=i&&i<=b))
    })
  }
}
assert.deepEqual(bands([12,1,30,42,9,100].map(gain=>({gain})),{rows:6,cols:1},10),[[[0,0],[2,3],[5,5]]])
const g=geometry(smooth)
close(rate(smooth,g.rc),0,1e-14)
for(const [kind,r,f,sigma,h,q,mode,B] of data('modal_controls')){
  const z=g[kind],lock=lockPoint(Math.PI,z.B)
  for(const [x,y] of [[g.rc,r],[z.phi,f],[g.sigma,sigma],[smooth.h,h],[z.q,q],[z.B,B],[lock.a,mode]])close(x,+y,1e-14)
  assert(z.valid)
}
for(const [r,f,peak] of [[g.rc+.04,g.center.phi,10.623494],[.618,0,1.783638]]){
  const path=trajectory(smooth,r,f)
  assert.equal(path.last,1200)
  assert(path.maxError<1e-9)
  close(path.gain[path.peak],peak,1e-6)
  console.log('Interior',r,'G',path.gain[path.peak],'max |ΔH|',path.maxError)
}
const {H}=invariant(smooth)
close(H(.618,0),0)
close(H(.618,-TAU),-H(.618,TAU))
assert(Math.abs(H(.618,TAU))>0.01)
assert(!geometry({...smooth,k:0}).center)
assert(!geometry({...smooth,A:.1}).saddle)
assert(!geometry({...smooth,h:10}).saddle.valid)
assert(trajectory({...smooth,E:-.8},.0002,0).last<1200)
console.log('Recursive time math checks passed')
