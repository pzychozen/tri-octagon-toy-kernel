// Existing Research 043/044 playback. Read only from the Lab and its source mesh.
import {readFileSync, writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame, turn, mul, sizes, eased, phaseFor, rad} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {gate, intervals} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
const read=file=>readFileSync(new URL(file,import.meta.url),'utf8')
const {shell:V,faces}=JSON.parse(read('../../../notebook/043_Monster_Cube/geometry.json'))
const F=frame({vertices:V,faces}), radius2=V[0].reduce((n,x)=>n+x*x,0), h2=4*V[0][2]**2
const pos=(s,w,yaw)=>[...V,...V.map(v=>mul(v,s)),[0,0,0]].map(v=>turn(mul(v,w),yaw))
const sq=(v,i,j)=>v[i].reduce((a,x,k)=>a+(x-v[j][k])**2,0)
const ids=[...Array(37).keys()]
const groups=[[0,1,6,7,15,16],[2,3,4,5,8,13],[9,10,11,12,14,17]]
const group=i=>groups.findIndex(g=>g.includes(i%18))
const pairs=ids.flatMap(i=>ids.slice(i+1).map(j=>[i,j,+(i<18&&j>=18&&j<36&&group(i)!==group(j))]))
const counts=[pairs.filter(r=>!r[2]).length,pairs.filter(r=>r[2]).length]
assert.deepEqual(counts,[450,216])
for (const v of V) assert(Math.abs(v.reduce((n,x)=>n+x*x,0)-radius2)<1e-12)
assert.equal(group(0),group(7))
assert.notEqual(group(0),group(3))
assert.equal(group(3),group(4))
const fold=a=>Math.abs(((a+30)%60+60)%60-30)
const alpha=(w,f)=>Math.acos(Math.min(1,w**(1/f)))/rad
// Maximum support of the three arc families, from the 043 inner gate derivation.
function predict(s,a){
  const t=(1-Math.sqrt(3)*Math.tan(a*rad))/2
  return +(s*(1-t+Math.SQRT2*Math.hypot(1,t))-2>4*Math.sqrt(3)*1e-12)
}
function infer(v,different){
  const a2=sq(v,0,18+(different?3:0)),b2=sq(v,0,18+(different?4:7))
  const u=(b2-a2)/h2,gap=Math.sqrt(Math.max(0,(a2-(different?u:0))/radius2))
  const w=(Math.sqrt(4*u+gap*gap)+gap)/2
  return {w,s:u/(w*w)}
}
// At the same phase cadence, the previous distance resolves which branch of the fold comes next.
function future(previous,now,ease){
  const toPhase=ease?phaseFor:t=>t
  const p=toPhase(now),before=toPhase(previous)
  const x=fold(p-1),y=fold(p+1)
  const after=Math.abs(x-before)<Math.abs(y-before)?y:x
  return ease?eased(after):after
}
const metrics={pairs:counts,frames:0,open:0,maxRatioError:[0,0],maxScaleError:0,maxWidthError:0,resizeFrames:0,
  pairErrors:[0,0],decodeErrors:[0,0],forecastErrors:[0,0],forecastPersistenceErrors:0,transitions:0}
const scans=[],rows=[]
for(const s of [.78,.84,.9,.97,.99])for(const ease of [false,true])for(const direction of [1,-1]){
  const base=pos(s,1,0)
  const l0=pairs.map(([i,j])=>Math.sqrt(sq(base,i,j)))
  const poses=Array.from({length:360},(_,i)=>{
    const p=.375+direction*i,theta=ease?eased(p):p,panels=gate(F,s,theta).panels
    assert(panels.every(a=>a.roots===2*a.count&&a.count===panels[0].count))
    return {theta,open:+!!panels[0].count}
  })
  for(const f of [0,.5,1]){
    const r={s,ease:+ease,direction,share:f,frames:360,open:0,transitions:0,naiveFalseOpen:0,naiveFalseClosed:0}
    const edge=intervals(.84).entry
    const cutoff=Math.cos(edge*rad)**.5
    const history=[[],[]]
    poses.forEach(({theta,open},i)=>{
      const {width}=sizes(F.d,'contact',s,theta,f)
      const vertices=pos(s,width,-theta/2)
      metrics.frames++;metrics.open+=open;r.open+=open
      r.transitions+=+(open!==poses[(i+1)%360].open)
      const naive=+(Math.sqrt(sq(vertices,0,1)/sq(base,0,1))<cutoff)
      if(naive!==open)r[naive?'naiveFalseOpen':'naiveFalseClosed']++
      for(let k=0;k<pairs.length;k++){
        const [a,b,category]=pairs[k]
        const ratio=Math.sqrt(sq(vertices,a,b))/l0[k]
        metrics.maxRatioError[category]=Math.max(metrics.maxRatioError[category],Math.abs(ratio-width))
        if(f>0)metrics.pairErrors[category]+=+(predict(s,alpha(ratio,f))!==open)
      }
      for(const different of [0,1]){
        const {s:estimate,w}=infer(vertices,different)
        metrics.maxScaleError=Math.max(metrics.maxScaleError,Math.abs(estimate-s))
        metrics.maxWidthError=Math.max(metrics.maxWidthError,Math.abs(w-width))
        if(f>0){
          const a=alpha(w,f)
          history[different].push({a,estimate})
          metrics.decodeErrors[different]+=+(predict(estimate,a)!==open)
        }
      }
    })
    if(f>0){
      metrics.resizeFrames+=360
      for(const different of [0,1])for(let i=0;i<360;i++){
        const {a,estimate}=history[different][i],prev=history[different][(i+359)%360].a
        const next=predict(estimate,future(prev,a,ease))
        metrics.forecastErrors[different]+=+(next!==poses[(i+1)%360].open)
      }
      metrics.forecastPersistenceErrors+=r.transitions
    }
    metrics.transitions+=r.transitions
    rows.push(r)
  }
}
for(const field of ['maxWidthError','maxScaleError'])assert(metrics[field]<1e-10)
assert(metrics.maxRatioError.every(x=>x<1e-12))
for(const field of ['pairErrors','decodeErrors','forecastErrors'])assert.deepEqual(metrics[field],[0,0])
for(const theta of [28.5,31.5,29.5,32.5]){
  const panel=gate(F,.84,theta).panels[0]
  scans.push({theta,...sizes(F.d,'contact',.84,theta,.5),flags:panel.active})
}
assert(Math.abs(scans[0].width-scans[1].width)<1e-12)
assert.notDeepEqual(scans[0].flags,scans[1].flags)
assert(scans[2].flags.length&&!scans[3].flags.length)
const alias=Math.acos(Math.sqrt(Math.cos(30*rad)))/rad
const alternatives=[[30,.5],[alias,1],[0,0],[30,0]].map(([theta,f])=>({
  theta,share:f,width:sizes(F.d,'contact',.84,theta,f).width,flags:gate(F,.84,theta).panels[0].active
}))
for(const i of [0,2]){
  assert(Math.abs(alternatives[i].width-alternatives[i+1].width)<1e-12)
  assert(!!alternatives[i].flags.length!==!!alternatives[i+1].flags.length)
}
const summary=JSON.stringify({metrics,scans,alternatives},null,2)+'\n'
const table=[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
for(const [file,data] of [['results.json',summary],['scans.csv',table]]){
  if(process.argv.includes('--save'))writeFileSync(new URL(file,import.meta.url),data)
  else assert.equal(read(file).replaceAll('\r',''),data)
}
console.log(summary)
console.table(rows.filter(r=>r.direction===1&&!r.ease))
