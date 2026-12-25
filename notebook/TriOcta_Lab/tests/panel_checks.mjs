import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {frame,turn} from '../web/cube-math.js'
import {portalPhysics as P} from '../web/portal-math.js'
import {windows,returnRows,pairPhase} from '../web/portal-return.js'
import {predict,wrapped} from '../web/portal-mirror.js'
import {panelMap,readPanels,preparePanel,sendPanel,intervene,panelTrial} from '../web/portal-panel.js'
const get=async path=>process.argv[2]?(await fetch('http://127.0.0.1:'+process.argv[2]+'/'+path)).json():
  JSON.parse(readFileSync(new URL('../web/'+path,import.meta.url)))
const mesh=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame(process.argv[2]?(await get('api/init')).mesh:{vertices:mesh.shell,faces:mesh.faces})
const plan=windows(F),study=await get('portal-panel-data.json'),base=panelMap(F)
const near=(x,y,d=1e-13)=>assert(Math.abs(x-y)<d,x+' vs '+y)
assert.equal(study.archive.length,48)
assert.equal(study.errors.samples,15360)
assert.equal(study.errors.small,0)
assert.equal(study.errors.previous,0)
for(let t=0;t<=720;t++){
  const G={...F,panels:F.panels.map(q=>({...q,n:turn(q.n,17.38)}))}
  for(const f of [F,G]){
    const map=panelMap(f,t/2)
    for(const [i,z] of map.weights.entries()){
      near(z[0],Math.cos(2*i*Math.PI/3));near(z[1],Math.sin(2*i*Math.PI/3))
    }
  }
}
const empty={x:[0,0,0],y:[0,0,0]}
assert.equal(readPanels([empty,empty],base).fromPower,null)
for(const clock of ['sync','ind']){
  const rows=returnRows(study.seed)
  for(const i of [256,410,715]){
    const [neg,pos]=[-1,1].map(sign=>preparePanel(rows[i],plan,clock,sign))
    for(const [k,test] of pos.entries()){
      const s=test.src,n=neg[k].src
      const u=readPanels(s,base),v=readPanels([s[1],s[0]],base)
      assert(u.valid)
      near(u.powers[0],v.powers[0]);near(u.powers[1],v.powers[2]);near(u.powers[2],v.powers[1])
      near(u.phase,u.fromPower);near(u.sum,u.energy)
      near(u.cross[1],Math.sqrt(3)/2*(u.powers[1]-u.powers[2]))
      const altered=intervene(s,'swap',n)
      near(wrapped(pairPhase(altered)-pairPhase(n)),0)
      near(wrapped(altered.map(P.angle).reduce((a,b)=>a+b)-s.map(P.angle).reduce((a,b)=>a+b)),0)
      for(let j=0;j<2;j++){
        const a=s[j],b=altered[j]
        for(const f of ['h','v','counter','m','z'])assert.equal(a[f],b[f])
        near(P.norm(a),P.norm(b))
        for(let k=0;k<3;k++){
          near(Math.hypot(a.x[k],a.y[k]),Math.hypot(b.x[k],b.y[k]))
          const rel=r=>Math.atan2(r.y[k],r.x[k])-P.angle(r)
          near(wrapped(rel(a)-rel(b)),0)
        }
      }
      assert.deepEqual(test.dest,neg[k].dest)
      const joint=sendPanel(s,test.dest,plan,base,'p1',{save:true})
      assert(joint.inner.every(r=>r.m===0))
      for(const q of joint.tape){
        assert.equal(q.used[0].p,1)
        assert.equal(q.used[0].rho,q.used[1].rho)
        near(q.used[0].rho,q.q/(1+q.q))
      }
      const first=panelTrial(F,plan,rows[i],clock,1,test.wait,'p1','clean')
      near(first.late,joint.late)
      const cfg=study.archive.find(q=>q.clock===clock&&q.wait===test.wait&&q.mode==='p1')
      assert.equal(predict(first.late,cfg.rules.late),1)
      const changed=sendPanel(altered,test.dest,plan,base,'p1')
      assert.equal(predict(changed.late,cfg.rules.late),k===0?1:-1)
    }
  }
  for(const run of study.archive.filter(q=>q.clock===clock&&q.wait===4096)){
    for(const cohort of ['test','repeat']){
      const clean=run.probes.clean[cohort]
      for(const k of ['late','close']){
        if(['p1','p2','flip'].includes(run.mode))assert.equal(clean[k].correct,1024)
        else assert.equal(clean[k].ties,1024)
        if(run.mode==='p1'){
          assert.equal(run.probes.swap[cohort][k].wrong,1024)
          assert.equal(run.probes.common[cohort][k].correct,1024)
          for(const name of ['out','back','erase'])assert.equal(run.probes[name][cohort][k].correct,512)
        }
      }
    }
  }
}
console.log('Panel geometry, phase exchange, energy, gate, reset, decoder, 48 conditions and both held-out cohorts passed.')
