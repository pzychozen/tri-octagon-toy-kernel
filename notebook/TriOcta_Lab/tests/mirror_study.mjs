import {writeFileSync,readFileSync,mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame} from '../web/cube-math.js'
import {standard,schedule} from '../web/portal-gate-math.js'
import {setup,dual,fit,score,startRows,wrapped,mirrorTimes} from '../web/portal-mirror.js'
const dir=new URL('../../042_Portal_Geometry/gated_pair/mirrored/',import.meta.url)
mkdirSync(dir,{recursive:true})
const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const plan=schedule(frame({vertices:ref.shell,faces:ref.faces}),standard())
assert.equal(plan.count,7)
const seed=42044096,rows=startRows(seed),configurations=[],archive=[]
const levels=[0,1e-12,1e-11,1e-10,1e-9,1e-8,1e-7,1e-6,.01]
for(const arm of ['I','H','Z','N'])for(const width of ['H','I'].includes(arm)?[.06,.001]:[.06]){
  for(const clock of ['sync','pair','ind','fixed'])
    configurations.push({arm,width,clock,pose:'mirror'})
}
for(const arm of ['I','N'])for(const pose of ['aligned','same','reverse','blocked','replayed']){
  const c={arm,width:arm==='I'?.001:.06,clock:pose==='replayed'?'ind':'sync',pose:['blocked','replayed'].includes(pose)?'mirror':pose}
  if(pose==='replayed')c.identical=true
  if(pose==='blocked')c.blocked=true
  configurations.push(c)
}
function save(name,v){writeFileSync(new URL(name,dir),v)}
save('starts.json',JSON.stringify(rows))
const csv=['case,clock,arm,width,pose,blocked,matched_force,lag,readout,sigma,correct,ties,wrong,accuracy,median_signed_gap']
const med=x=>{const z=x.slice().sort((a,b)=>a-b);return (z[z.length/2]+z[z.length/2-1])/2}
for(const [i,cfg] of configurations.entries()){
  const pairs=rows.map(r=>{
    const s=setup(cfg,r)
    return [-1,1].map(sign=>dual(s,cfg,plan,sign).phases)
  })
  save('phases_'+i+'.csv',['pair,sign,'+mirrorTimes.join(','),...pairs.flatMap((q,j)=>q.map((r,k)=>[j,2*k-1,...r].join(',')))].join('\n')+'\n')
  const measurements=mirrorTimes.map((lag,t)=>{
    const scalar=pairs.flatMap((p,j)=>p.map((v,k)=>[v[t],2*k-1,j]))
    const train=scalar.slice(0,512),test=scalar.slice(512)
    const rule=fit(train),linear=fit(train,false)
    const gap=med(pairs.slice(256).map(p=>wrapped(p[1][t]-p[0][t])))
    const check=(tag,data,sigma=0,fitRule=rule)=>{
      const s=score(data,fitRule)
      csv.push([i,cfg.clock,cfg.arm,cfg.width,cfg.pose,+!!cfg.blocked,+!!cfg.identical,lag,tag,sigma,s.correct,s.ties,s.wrong,s.accuracy,gap].join(','))
      return s
    }
    const clean=check('intervals',test),simple=check('midpoint',test,0,linear)
    const shuffled=check('shuffle',test.map(([x,s,j])=>[x,s*(j%2?1:-1)]))
    const shared=check('shared',test,1)
    const noise=lag===4096?levels.map(sigma=>check('independent',test.map(([x,s,j])=>[wrapped(x+sigma*(rows[j].u-rows[j].v)),s]),sigma)):[]
    return {lag,gap,clean,simple,shuffled,shared,noise,...(lag===4096?{rule,linear}:{} )}
  })
  // Rotate before contact to verify the equivariant shortcut used for orientation errors.
  for(const [shared,sigma] of [[1,0],[0,1e-8]])for(const j of [272,517]){
    const x=dual(setup({...cfg,sigma,shared},rows[j]),cfg,plan,1).phases.at(-1)
    assert(Math.abs(wrapped(x-pairs[j][1].at(-1)-sigma*(rows[j].u-rows[j].v)))<2e-13)
  }
  archive.push({id:i,...cfg,measurements})
  const m=measurements.at(-1)
  console.log(i,cfg.clock,cfg.arm,cfg.width,cfg.pose,m.clean.accuracy,m.simple.accuracy,m.gap)
  save('scores.csv',csv.join('\n')+'\n')
}
writeFileSync(new URL('../web/portal-mirror-data.json',import.meta.url),JSON.stringify({seed,levels,archive}))
