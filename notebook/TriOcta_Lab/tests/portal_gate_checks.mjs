import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame,geometry} from '../web/cube-math.js'
import {gate} from '../web/inner-gate.js'
import {standard,schedule,episode,trace,isolated,orientations,preparePair,classify,samples} from '../web/portal-gate-math.js'
import {portalPhysics as P} from '../web/portal-math.js'
import {faceFrames,startRows,setup,dual,wrapped,score} from '../web/portal-mirror.js'
import {windows,relay,returnRows,waits,spinning} from '../web/portal-return.js'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const ref=JSON.parse(read('../../043_Monster_Cube/geometry.json')),port=process.argv[2]
assert(!port||/^\d+$/.test(port))
const load=async name=>port?(await fetch('http://127.0.0.1:'+port+'/portal-'+name+'-data.json')).json():JSON.parse(read('../web/portal-'+name+'-data.json'))
const F=frame(port?(await(await fetch('http://127.0.0.1:'+port+'/api/init')).json()).mesh:{vertices:ref.shell,faces:ref.faces})
const p=standard(),plan=schedule(F,p),data=await load('gate'),mirror=await load('mirror'),ret=await load('return')
const near=(x,y,d=1e-13)=>assert(Math.abs(x-y)<d,x+' vs '+y)
assert.deepEqual(plan.steps.map(s=>s.theta),[28.5,29,29.5,30,30.5,31,31.5])
assert.equal(plan.count,7)
assert.equal(schedule(F,{...p,s:.78}).count,0)
for(const route of ['early','late'])assert.equal(schedule(F,{...p,route}).count,7)
const E=episode(F,p,data.pairs[410],4096),trace0=trace(E),v=trace0[67]
near(v.h,3.77456e-11,1e-14);near(v.v,8.55694e-11,1e-14);near(v.norm,-4.5832e-11,1e-14)
for(const c of E.cases)assert(c.rows.every((r,i)=>r.b.m===0&&(i<7?!!r.a:r.a===null)))
assert(isolated(E,'reset').every(x=>Object.values(x).every(y=>y===0)))
assert.deepEqual(isolated(E,'whole'),trace0.slice(7))
const angles=orientations(E)
assert(angles[1].points.at(-1).phase< -1e-11&&angles[5].points.at(-1).phase>1e-11)
for(const route of ['blocked','left','right']){
  const gaps=trace(episode(F,{...p,route},E.row))
  if(route==='blocked')assert(gaps.every(row=>Object.values(row).every(x=>x===0)))
  else assert.deepEqual(gaps,trace0.slice(0,gaps.length))
}
const starts=data.pairs.slice(0,256).concat(data.fresh)
const batch=starts.map(row=>{
  const pair=preparePair(p,row)
  return {clock:(pair[1].counter+7)%4,samples:[-1,1].map(s=>samples(pair,p,plan,s))}
})
for(const [key,k] of [['standard',.90478515625],['shell',.88525390625]]){
  const z=classify(batch,key,0,42)
  near(z[4].accuracy,k)
  assert.equal(z[5].tie,1024)
}
const win=windows(F)
assert.deepEqual(win,ret.plan)
for(let k=0;k<127;k++){
  const g=gate(F,.84,28.5+.5*k)
  assert(g.panels.every(panel=>!!panel.count===(k<7||k>=120)))
}
let maxFace=0
for(let t=0;t<=720;t++)for(const layer of geometry(F,'contact',.84,t/2,.5).layers){
  const [a,b]=faceFrames(layer)
  for(let j=0;j<3;j++){
    assert.equal(a.ids[j]^7,b.ids[j])
    for(let k=0;k<3;k++){
      near(a.pts[j][k],-b.pts[j][k])
      near(a.u[k],-b.u[k]);near(a.v[k],b.v[k]);near(a.n[k],-b.n[k])
    }
    maxFace=Math.max(maxFace,Math.abs(a.local[j][0]-b.local[j][0]),Math.abs(a.local[j][1]+b.local[j][1]))
  }
}
assert(maxFace<1e-14)
const raw=startRows(mirror.seed)
for(const cfg of mirror.archive){
  const prep=setup(cfg,raw[410]),m=cfg.measurements.at(-1)
  near(wrapped(P.angle(prep.one)-P.angle(prep.two)),0)
  if(cfg.pose==='mirror')for(let j=0;j<3;j++){
    const phi=t=>Math.atan2(t.y[j],t.x[j])
    near(wrapped(phi(prep.one)+phi(prep.two)-2*raw[410].bearing),0)
  }
  const o=dual(prep,cfg,plan,1,true)
  assert(o.states.every(t=>t.left!==t.right&&t.left.m===0&&t.right.m===0))
  if(cfg.identical)assert(o.inputs.every(q=>q.f[0]===q.g[0]&&q.f[1]===q.g[1]))
  const rows=read('../../042_Portal_Geometry/gated_pair/mirrored/phases_'+cfg.id+'.csv').trim().split(/\r?\n/).slice(1)
  near(o.phases.at(-1),+rows[821].split(',').at(-1))
  const test=rows.slice(512).map(r=>{const x=r.split(',');return [+x.at(-1),+x[1]]})
  assert.deepEqual(score(test,m.rule),m.clean)
}
const all=returnRows(ret.seed)
for(const arm of ret.archive){
  assert.equal(arm.constant.length,16)
  for(const test of arm.constant){
    const s=spinning(F,test.speed,test.offset)
    assert.equal(s.wait,test.wait)
    assert.equal(s.outgoing.length,test.count)
    assert.equal(s.incoming.length,test.count)
    if(!test.count)assert.equal(test.inner.ties,1024)
    if(test.speed===3&&test.offset===0&&arm.id===0){
      assert.equal(test.inner.frozen.correct,1024)
      assert.equal(test.wait,19)
      assert(test.jitter[2]<.6)
    }
  }
  const [a,b]=[-1,1].map(s=>relay(all[410],win,s,arm.cfg,true))
  for(let i=0;i<waits.length;i++){
    assert.deepEqual(a[i].saved,b[i].saved)
    for(const r of [a[i],b[i]])for(const t of [...r.init,...r.saved,...r.outerStates,...r.final])assert.equal(t.m,0)
    if(arm.cfg.cut||arm.cfg.blocked)assert.deepEqual(a[i].final,b[i].final)
  }
  assert.equal(arm.measurements.at(-1).inner.ties,1024)
  if([0,1,5,7].includes(arm.id))assert.equal(arm.measurements[3].inner.correct,1024)
  if([2,3,4,6].includes(arm.id))assert.equal(arm.measurements[3].inner.ties,1024)
}
console.log('Portal checks passed. Seven writes, 113 closed ticks, seven returns. Face residual',maxFace,'across 721 angles on both cubes.',mirror.archive.length,'mirrored arms and',ret.archive.length,'return arms.')
