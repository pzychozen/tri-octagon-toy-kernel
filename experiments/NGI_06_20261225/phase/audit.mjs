// Standalone NGI 06 phase-storage audit. Reads Lab sources and geometry.
// Usage: node audit.mjs [checkout] > audit.json
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL,fileURLToPath} from 'node:url'
const root=resolve(process.argv[2]??fileURLToPath(new URL('../../..',import.meta.url)),'notebook')
const lab=file=>import(pathToFileURL(resolve(root,'TriOcta_Lab/web',file+'.js')).href)
const {portalPhysics:P}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {receiverPair,rngFor,startRows}=await lab('portal-mirror')
const {frame}=await lab('cube-math')
const {panelMap,readPanels}=await lab('portal-panel')
const geometry=JSON.parse(readFileSync(resolve(root,'043_Monster_Cube/geometry.json')))
const panel=panelMap(frame({vertices:geometry.shell,faces:geometry.faces}))
const pi=Math.PI, deg=pi/180, tau=2*pi
const wrap=a=>Math.atan2(Math.sin(a),Math.cos(a))
const dist=(a,b)=>Math.abs(wrap(a-b))
const positive=a=>a<0?a+tau:a
const powers=(a,b)=>readPanels([a,b],panel).powers
const turn=(s,a)=>P.transform(s,'turn',a)
function phase(a,b){
  const [p,q,r]=powers(a,b)
  const x=p-(q+r)/2,y=Math.sqrt(3)*(q-r)/2
  assert(Math.hypot(x,y)>1e-10)
  return Math.atan2(y,x)
}
function write([,ob,ia,ib],lo,hi){
  turn(ia,wrap(lo-phase(ia,ob)))
  turn(ib,wrap(hi-phase(ib,ob)))
}
// Fixed lower -> upper order. Do not infer the sign by taking the shortest arc.
function decode(lo,span){
  const width=positive(span)/2
  return {lo,hi:wrap(lo+2*width),center:wrap(lo+width),width}
}
function read([,ob,ia,ib]){
  const lo=phase(ia,ob),hi=phase(ib,ob)
  return decode(lo,wrap(hi-lo))
}
function oneCross([,ob,ia,ib]){
  return decode(phase(ia,ob),phase(ib,ia))
}
const seed=6021225, n=64, rng=rngFor(seed)
const angle=()=>tau*(rng()-.5)
const rows=startRows(seed+1,n*2)
const cases=Array.from({length:n},(_,j)=>({
  outer:rows[2*j],inner:rows[2*j+1],oa:angle(),ia:angle(),
  center:angle(),width:[30,60,90,6+83*rng()][j%4]*deg,
  offset:angle(),error:Array.from({length:4},()=>deg*(2*rng()-1))
}))
function wait(s,t,rate=0){
  for(let tick=0;tick<t;tick++){
    for(const a of s)free(a,'Z')
    if(rate){turn(s[2],rate);turn(s[3],rate)}
  }
  for(const a of s)assert.equal(a.m,0)
}
function prepare(c,settle=128){
  const faces=[]
  for(const [row,bearing] of [[c.outer,c.oa],[c.inner,c.ia]]){
    const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
    turn(one,bearing)
    faces.push(one,two)
  }
  wait(faces,settle)
  return faces
}
const errs=(a,b)=>[dist(a.lo,b.lo),dist(a.hi,b.hi),dist(a.center,b.center),Math.abs(a.width-b.width)]
const target=c=>decode(wrap(c.center-c.width),2*c.width)
function settling(ticks,hold,count){
  const worst=[0,0,0,0]
  for(const c of cases.slice(0,count)){
    const s=prepare(c,ticks),t=target(c)
    write(s,t.lo,t.hi)
    wait(s,hold)
    errs(read(s),t).forEach((v,i)=>worst[i]=Math.max(worst[i],v))
  }
  return {ticks,hold,count,worstRadians:worst}
}
const settlingResults=[0,1,4,8,16,32,128].map(t=>settling(t,4096,16))
settlingResults.push(settling(128,65536,16))
assert(settlingResults[0].worstRadians[0]>1e-4)
assert(Math.max(...settlingResults.at(-1).worstRadians)<1e-10)

const margins=[.25,5]
const inside=(a,v)=>dist(a,v.center)<v.width
const clean=()=>[0,0,0,0]
const controls={
  clean,
  allTogether:c=>Array(4).fill(c.offset),
  innerPreWrite:clean,
  innerPostWrite:c=>[0,0,c.offset,c.offset],
  innerReversed:()=>[0,0,pi,pi],
  outerTogether:c=>[c.offset,c.offset,0,0],
  independent1deg:c=>c.error,
  outward1deg:()=>[0,0,-deg,deg],
  innerDrift:clean
}
function run(mode){
  const misses=Object.fromEntries(margins.map(m=>[m,{n:0,falseAllow:0,falseBlock:0}]))
  const max={edge:0,center:0,width:0,oneCross:0,prediction:0}
  let first,overSemicircle=0
  for(const [j,c] of cases.entries()){
    const s=prepare(c),t=target(c)
    if(mode==='innerPreWrite'){turn(s[2],c.offset);turn(s[3],c.offset)}
    write(s,t.lo,t.hi)
    const shift=controls[mode](c),rate=mode==='innerDrift'?.0001*deg:0
    shift.forEach((a,i)=>turn(s[i],a))
    wait(s,4096,rate)
    const v=read(s),[lo,hi,center,width]=errs(v,t)
    const a=shift[2]-shift[1]+4096*rate,b=shift[3]-shift[1]+4096*rate
    const pred=decode(wrap(t.lo+a),2*t.width+b-a)
    max.edge=Math.max(max.edge,lo,hi)
    max.center=Math.max(max.center,center)
    max.width=Math.max(max.width,width)
    max.oneCross=Math.max(max.oneCross,...errs(v,oneCross(s)))
    max.prediction=Math.max(max.prediction,...errs(v,pred))
    overSemicircle+=+(v.width>pi/2+1e-10)
    for(const m of margins){
      for(const e of [t.lo,t.hi])for(const sign of [-1,1]){
        const normal=wrap(e+sign*m*deg)
        const expected=inside(normal,t),accepted=inside(normal,v),out=misses[m]
        out.n++
        if(expected!==accepted){
          out[expected?'falseBlock':'falseAllow']++
          first??={index:j,margin:m,normal,expected,accepted,target:t,read:v}
        }
      }
    }
  }
  assert(max.oneCross<1e-10 && max.prediction<1e-10)
  if(['clean','allTogether','innerPreWrite'].includes(mode))assert(max.edge<1e-10 && !first)
  if(['innerPostWrite','outerTogether','innerReversed','innerDrift'].includes(mode))assert(max.width<1e-10)
  if(['independent1deg','outward1deg','innerDrift'].includes(mode))assert.equal(misses[5].falseBlock+misses[5].falseAllow,0)
  return {maxRadians:max,overSemicircle,misses,first}
}
const results=Object.fromEntries(Object.keys(controls).map(m=>[m,run(m)]))
// Two independent continuous runs. Both local readers get indistinguishable
// powers although the ideal answer at the same normal is opposite.
function collision(reverse){
  const c=cases[0],s=prepare(c)
  write(s,-30*deg,+30*deg)
  if(reverse){P.transform(s[2],'half');P.transform(s[3],'half')}
  wait(s,4096)
  const [oa,ob,ia,ib]=s,v=read(s)
  return {inner:powers(ib,ia),outer:powers(oa,ob),cross:powers(ia,ob),acceptZero:inside(0,v)}
}
const a=collision(false),b=collision(true)
assert.equal(a.acceptZero,true)
assert.equal(b.acceptZero,false)
const localError=Math.max(...['outer','inner'].flatMap(k=>a[k].map((x,i)=>Math.abs(x-b[k][i]))))
assert(localError<1e-11)
const antipodes=[]
for(const c of cases.filter(c=>c.width===90*deg)){
  const s=prepare(c),t=target(c)
  write(s,t.lo,t.hi)
  wait(s,4096)
  const v=read(s)
  const naive=v.lo+wrap(v.hi-v.lo)/2
  antipodes.push([dist(v.center,t.center),dist(naive,t.center)])
}
const countBad=k=>antipodes.filter(row=>row[k]>pi/2).length
assert.equal(countBad(0),0)
// Counterexample with two feasible lesson histories, using the exact 05 outer reader.
const {make,advance,observe,present,rotate,scale,input,aspect}=await import('../../NGI_05_20261225/continuous/receiver.mjs')
function history(alpha){
  const c=cases[0],outer=make('arc',c.outer,-c.oa),inner=make('fixed',c.inner,-c.ia)
  const s=[...outer.pair,...inner.pair]
  const axes=[...input,...input.map(v=>rotate(v,alpha*deg))]
  const labels=[1,1,1,-1]
  for(const [i,axis] of axes.entries()){
    const z=scale(axis,.5),o=observe(outer,z),wrong=o.response!==labels[i]
    if(i>=2){
      const sign=o.response*(wrong?-1:1)
      const h=wrap(phase(...outer.pair)-Math.atan2(sign*o.i,sign*o.r))
      if(i===2)write(s,h-pi/2,h+pi/2)
      else {
        const v=read(s),d=wrap(h-v.center)
        write(s,v.center+Math.max(-v.width,d-pi/2),v.center+Math.min(v.width,d+pi/2))
      }
    }
    assert(!present(outer,z,o,wrong,false).reject)
    const ticks=i%2===1?4097:1
    advance(outer,ticks)
    advance(inner,ticks)
  }
  const arc=read(s)
  const before={outerCenter:phase(...outer.pair),outerWidth:outer.width,
    outer:powers(...outer.pair),inner:powers(...inner.pair),
    interval:arc,allowZero:inside(0,arc)}
  // Evaluator forces the same candidate in both runs, including the unsafe one.
  const d=Math.sqrt(1.5),e=-Math.SQRT1_2
  outer.T=[[d,e],[e,d]]
  outer.width=null
  outer.method='fixed'
  turn(s[0],30*deg-phase(...outer.pair))
  wait(s,4096)
  const gains=axes.map(axis=>observe(outer,axis).gain)
  assert(Math.abs(gains[0]-.5)<1e-12 && Math.abs(gains[1]+.5)<1e-12)
  assert.equal(before.allowZero,gains[2]>0 && gains[3]<0)
  return {alpha,before,after:{aspect:aspect(outer.T),gains}}
}
const histories=[history(-115),history(-65)]
const necessaryRatioFirst=2/(1+Math.sqrt(3)*Math.tan(-25*deg))
assert(necessaryRatioFirst>9 && histories[1].after.aspect<9)
const localView=({before:v})=>[v.outerCenter,v.outerWidth,...v.inner,...v.outer]
const localViewError=Math.max(...localView(histories[0]).map((v,i)=>Math.abs(v-localView(histories[1])[i])))
assert(localViewError<1e-12)
assert.deepEqual(histories.map(r=>r.before.allowZero),[false,true])
console.log(JSON.stringify({seed,n,settlingResults,results,collision:{a,b,localError},histories,localViewError,necessaryRatioFirst,
  antipodes:{n:antipodes.length,orderedWrong:countBad(0),shortestWrong:countBad(1)}},null,2))
