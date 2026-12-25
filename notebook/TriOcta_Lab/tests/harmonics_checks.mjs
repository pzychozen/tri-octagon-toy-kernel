import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {arc,flags,frame,geometry,ratio} from '../web/cube-math.js'
import {gate,lower,upper,triple,tripleAngle,grid,intervals,supports,gateCoefficients} from '../web/inner-gate.js'
import {archive,trajectory,outlines,rings,spinProfiles,coverage,turnPair} from '../web/harmonic-math.js'
import {trial} from '../web/gate-trial.js'
const json=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)))
const ref=json('../../043_Monster_Cube/geometry.json'),data=json('../web/harmonics-data.json')
const port=process.argv[2]
assert(!port||/^\d+$/.test(port))
const F=frame(port?(await(await fetch('http://127.0.0.1:'+port+'/api/init')).json()).mesh:{vertices:ref.shell,faces:ref.faces})
const near=(x,y,t=1e-11)=>assert(Math.abs(x-y)<t,x+' vs '+y)
const dot=(p,q)=>p.reduce((a,v,i)=>a+v*q[i],0)
let tests=0,margin=1,err=0,roots=0
for(const s of [.78,.84,.97,lower,upper,.99,.90]){
  const n=s===.78||s===.84?36000:3600
  for(let k=0;k<=n;k++){
    const t=k*360/n,g=gate(F,s,t),signs=supports(s,t)
    assert(g.wireGap<0)
    for(const p of g.panels){
      tests+=p.arcs.length
      near(p.peak,Math.max(...signs))
      assert.equal(p.count,signs.filter(x=>x>1e-12).length)
      const panel=F.panels[p.panel]
      for(const a of p.arcs){
        assert.equal(a.cuts.length,a.active?2:a.tangent?1:0)
        for(const cut of a.cuts){
          roots++;margin=Math.min(margin,cut.margin)
          err=Math.max(err,Math.abs(dot(panel.n,cut.point)-panel.dist))
          assert(cut.u>=0&&cut.u<=1)
          near(Math.hypot(...cut.point),g.inner.r)
        }
        if(k%600===0)for(let j=0;j<=10;j++){
          assert(dot(panel.n,arc(g.inner,flags[a.id],j/10))-panel.dist<=a.gap+1e-12)
        }
      }
    }
  }
}
console.log({tests,roots,margin,err})
assert(margin>0&&err<1e-12)
for(const [a,ids] of [[28,[]],[28.5,[2]],[30,[2,14]],[31.5,[14]],[32,[]]]){
  const g=gate(F,.84,a)
  assert.deepEqual(g.panels[0].active,ids)
  for(const f of [0,.5,1]){
    const {layers}=geometry(F,'contact',.84,a,f)
    near(layers[1].r/layers[0].w,g.inner.r)
    for(const arcID of ids){
      const v=flags[arcID]
      const cut=g.panels[0].arcs[arcID].cuts[0]
      near(dot(F.panels[0].n,arc(layers[1],v,cut.u)),layers[0].w*F.d)
    }
  }
}
near(ratio(28.5),ratio(31.5))
const at=gate(F,triple,tripleAngle).panels[0],above=gate(F,.99,tripleAngle).panels[0]
assert.deepEqual(at.active,[2]);assert.deepEqual(at.tangent,[6,14])
assert.deepEqual(above.active,[2,6,14]);assert.equal(above.roots,6)
for(const s of [triple,.97])assert.equal(intervals(s).weights[3],0)
near(intervals(.99).weights[3],.28328342994558514)
assert.equal(grid(F,.99,360,0).histogram[3],108)
for(const [s,a] of [[lower,30],[upper,0]]){
  const q=gate(F,s,a).panels[0]
  assert.equal(q.count,0)
  assert.equal(q.tangent.length,2)
}
const {coverage:D,easedCoverage,entry}=intervals(.84)
near(entry,28.28004683,1e-8);near(easedCoverage,.33265787,1e-8)
near(D,.05733177,1e-8)
for(const d of [1,-1])for(const off of [0,1.25]){
  const z=grid(F,.84,144,off,d)
  assert.deepEqual(z.histogram,off?[132,12,0,0]:[138,0,6,0])
  near(z.mean,1/12)
}
const {m6,m12}=gateCoefficients(D)
near(m6,-.0570223,1e-7);near(m12,.0560999,1e-7)
const spins=spinProfiles(F,.84,0,2)
near(spins[1].modes[2].re,m6,.002)
near(spins[1].modes[3].re,m12,.002)
for(const [i,m] of [3,4,6].entries()){
  const plain=outlines(F,0,0)[i].modes
  for(const o of plain)if(o.m%m!==0)assert(o.lab.phase===null)
  const moved=outlines(F,45,12)[i].modes
  near(moved[i].moving.re,plain[i].lab.re)
  assert(moved[3].lab.mag>0)
}
const source=rings({theta:0}),turned=rings({theta:45})
near(source.modes[3].lab.re,-turned.modes[3].lab.re)
near(source.modes[3].lab.re,turned.modes[3].moving.re)
const radial=method=>rings({z:0,contrast:0,method}).modes[3]
assert.equal(radial('analytic').lab.phase,null)
near(radial('nearest').lab.mag,.01071257245669,1e-8)
near(radial('bilinear').lab.mag,.000066469746,1e-8)
assert(data.heights.filter(r=>r.shape==='box').every(r=>r.modes[3].mag===null))
const atHeight=h=>turnPair(data.heights.filter(r=>r.shape==='pyramid'&&r.h===h))
near(atHeight(1).common.mag,4.398078625694097)
near(atHeight(1).contrast.mag,.3031838056773888)
assert.equal(atHeight(1.1),null)
const A=archive(data,.75,104)
near(A.diff,.0001060833333333);near(A.absolute,.0623815)
let checked=0
for(const b of data.blocks){
  assert(coverage(b.targets)<=1/3+1e-12)
  for(const [i,counts] of b.counts.entries()){
    const T=trajectory(data.starts[b.first+i],b.targets,0,false)
    near(T.lock[+(b.mode==='heading')],counts[0]/2400)
    checked++
  }
}
assert.equal(checked,8000)
for(const s of [.78,.84,.97]){
  const r=trial(s,.98,.15,true,42).test
  near(r[0].after,.5)
  near(r[2].opens,r[3].opens)
  if(s===.78)near(r[2].gap,0)
  if(s===.97)near(r[2].gap,r[1].gap)
  if(s===.84){assert(r[2].gap>0);near(r[3].gap,0)}
}
console.log('All 8000 zero-coupling readouts, geometry, analytic windows, harmonics and isolated controls passed.')
