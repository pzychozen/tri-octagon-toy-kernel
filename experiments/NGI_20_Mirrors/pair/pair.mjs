// NGI 20. Two 042 receivers, independently evolving after a signed gated write.
// The transport of both sums and the return comparison are experimental.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const lab=new URL('../../../notebook/',import.meta.url)
const web=n=>import(new URL('TriOcta_Lab/web/'+n+'.js',lab))
const {portalPhysics:P}=await web('portal-math')
const {frame}=await web('cube-math')
const {panelMap,readPanels}=await web('portal-panel')
const {setup,dual,fit,predict,startRows,wrapped}=await web('portal-mirror')
const {schedule,standard,free}=await web('portal-gate-math')
const g=JSON.parse(readFileSync(new URL('043_Monster_Cube/geometry.json',lab)))
const F=frame({vertices:g.shell,faces:g.faces})
const plan=schedule(F,standard()), map=panelMap(F,30)
assert.equal(plan.count,7)
const cfg={arm:'N',clock:'ind',width:.06,pose:'mirror',tilt:.30}
const right=Math.PI/2
const trials=[],summary=[],tol=1e-9
const delta=(a,b)=>Math.abs(wrapped(a-b))
let worstPanel=0
function measure(pair) {
  assert(pair.every(s=>s.m===0))
  const cut=readPanels(pair,map)
  assert(cut.valid)
  worstPanel=Math.max(worstPanel,delta(cut.phase,cut.fromPower))
  return cut.fromPower
}
function evolve(row,sign) {
  const done=dual(setup(cfg,row),cfg,plan,sign,true).states.at(-1)
  assert.equal(done.tick,4096)
  const launch=[done.left,done.right]
  const now=launch.map(P.copy)
  for(let i=0;i<15;i++)for(const s of now)free(s,'Z')
  return {launch,now}
}
function packet(pair,x,y) {
  // The sole observation of the incoming pair is the panel-derived angle.
  const rotated=pair.map(P.copy)
  P.transform(rotated[0],'turn',x)
  P.transform(rotated[1],'turn',y)
  return measure(rotated)
}
const cal=[]
for(const row of startRows(2081701,256))for(const sign of [-1,1]){
  const prep=setup(cfg,row)
  cal.push([dual(prep,cfg,plan,sign).phases.at(-1),sign])
}
const model=fit(cal)
const fresh=startRows(2081702,256)
const cases=fresh.map(row=>[-1,1].map(sign=>evolve(row,sign)))
const errors=startRows(2081703,256)
for(let i=0;i<fresh.length;i++)for(const [j,sign] of [-1,1].entries()){
  const alt=(i+1)%fresh.length
  const x=fresh[i],u=errors[i],v=fresh[alt]
  const {launch,now}=cases[i][j]
  const current=measure(now)
  const foreign=cases[alt][j].launch
  const fixed=evolve({...v,a:x.a,b:x.b,c:x.c},sign).launch
  const opposite=cases[i][1-j].launch
  const run=(kind,src,a,b,label)=>{
    const received=packet(src,a,b)
    const error=delta(received,current)
    const guess=predict(received,model)
    const axis=delta(P.angle(src[0])+a,P.angle(now[0]))
    trials.push({start:i,sign,kind,label,received,current,error,guess,axis})
  }
  run('own',launch,0,0,sign)
  run('both90',launch,right,right,sign)
  run('bothRandom',launch,u.bearing,u.bearing,sign)
  run('first90',launch,right,0,sign)
  run('opposed90',launch,right,-right,sign)
  for(const noise of [1e-9,1e-8,1e-7,1e-6])run('noise'+noise,launch,right+u.u*noise,right+u.v*noise,sign)
  run('otherSame',foreign,right,right,sign)
  run('otherOpposite',cases[alt][1-j].launch,right,right,-sign)
  run('otherMatched',fixed,right,right,sign)
  run('sameOpposite',opposite,right,right,-sign)
}
assert(worstPanel<1e-12)
for(const kind of new Set(trials.map(r=>r.kind))){
  const rows=trials.filter(r=>r.kind===kind),n=rows.length
  const count=f=>rows.filter(f).length
  const median=rows.map(r=>r.error).sort((x,y)=>x-y)
  summary.push({kind,n,contentCorrect:count(r=>r.guess===r.label),abstain:count(r=>!r.guess),
    agrees:count(r=>r.guess===r.sign),axisPass:count(r=>r.axis<=tol),pairPass:count(r=>r.error<=tol),
    loosePass:count(r=>r.error<=1e-7),medianError:(median[n/2-1]+median[n/2])/2,maxError:median.at(-1)})
}
const index=Object.fromEntries(summary.map(r=>[r.kind,r]))
for(const kind of ['own','both90','bothRandom','otherMatched']){
  assert.equal(index[kind].n,512)
  assert.equal(index[kind].contentCorrect,512)
  assert.equal(index[kind].pairPass,512)
}
for(const kind of ['first90','opposed90','otherOpposite','sameOpposite']){
  assert.equal(index[kind].pairPass,0)
}
assert.equal(index.both90.axisPass,0)
assert.equal(index.otherSame.pairPass,412)
console.table(summary)
console.log('Largest panel error',worstPanel)
function emit(name,rows){
  const url=new URL(name+'.csv',import.meta.url)
  const body=[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n'
  if(process.argv.includes('--write'))writeFileSync(url,body)
  else assert(readFileSync(url,'utf8').replaceAll('\r','')===body)
}
emit('trials',trials)
emit('scores',summary)
