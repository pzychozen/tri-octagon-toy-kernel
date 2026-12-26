// NGI 14 guard. Same enrollment, proposal, spring, sign and margin rules as
// NGI 13 guard/study.mjs. The examiner holds answers. A write sees only the
// local relative counters, the chart and its assigned new symbol(s).
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {panelMap} from '../../../notebook/TriOcta_Lab/web/portal-panel.js'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {scale,rotate,aspect,startRows,make as facePair,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {make,local,teach,observe,propose,payload,advanceAll,wrap,move,D,angle} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {encode,decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {encodeInner,encodeOuter,readInner,readOuter} from '../../NGI_10_20261225/trial/register.mjs'
const {abs,max,min,PI,cos,sin,asin,sign,floor,hypot}=Math
const tol=1e-9, third=2*PI/3
const text=p=>readFileSync(new URL(p,import.meta.url),'utf8')
const mesh=JSON.parse(text('../../../notebook/043_Monster_Cube/geometry.json'))
const panels=panelMap(frame({vertices:mesh.shell,faces:mesh.faces})).weights
assert(panels.every((u,i)=>abs(wrap(angle(u)-third*i))<1e-12))
const diff=(a,b)=>max(...a.map((x,i)=>abs(x-b[i])))
const adiff=(a,b)=>max(...a.map((x,i)=>abs(wrap(x-b[i]))))
const mod=(i,n=3)=>((i%n)+n)%n
const counters=s=>s.pair.map(f=>f.counter)
export function read(s){
  const b=s.pair[1],x=b.x[0]+b.x[1]+b.x[2],y=b.y[0]+b.y[1]+b.y[2]
  const [one,two]=counters(s),power=panels.map(([r,i])=>x*r+y*i),order=[0,1,2].sort((j,k)=>power[k]-power[j])
  assert(hypot(x,y)>1e-10&&power[order[0]]-power[order[1]]>1e-10)
  return [order[0],mod(one-two)]
}
// Unspecified coordinates keep their previous value. A live controller may
// provide its own local group turn when the seventh triad is private.
export function write(s,[p,c],turn=q=>[...s.pair,s.extra[2]].forEach(f=>move(f,q))){
  const [a,b]=read(s),i=mod((p??a)-a),j=mod((c??b)-b),f=s.pair[0]
  const rad=i===2?-third:i*third
  if(i)turn(rad)
  const prior=f.counter
  if(j)f.counter=(prior+4*j)%12
  assert.equal(f.counter%4,prior%4)
  assert.deepEqual(read(s),[p??a,c??b])
  return {a,b,deg:i===2?-120:120*i,ticks:4*j,prior,after:f.counter}
}
const ds=designs(true),bank=text('../../NGI_08_20261225/evidence/fresh/clean.csv').trim().split(/\r?\n/)
const valid=bank.shift().split(',').indexOf('valid')
const ids=bank.flatMap((r,i)=>+r.split(',')[valid]?[i]:[])
assert.equal(ids.length,414)
const options={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const widths=s=>[local(s.pair),local(s.inner)]
const gains=(s,g)=>g.axes.map(a=>observe(s,a).gain)
const extra=s=>s.extra.map((f,k)=>local([f,k===2?s.pair[1]:s.inner[1]]))
const edges=([a,b])=>recover(a,abs(b)/2,.5)
export function base(h){
  const index=ids[floor(h*ids.length/192)]
  const {b,j,labels,inside,group,requested}=ds[index],axes=b.axes
  const s=make([b.row,b.bearing,inside,.271+group])
  for(const [i,{k,t}] of b.lessons.entries()){
    const z=scale(axes[k],t)
    teach(s,z,observe(s,z).response!==labels[k]*sign(t),i)
  }
  const A=widths(s),goal={index,j,axes,labels,requested,A,edges:edges(A),word:payload(s.inner),old:gains(s,{axes})}
  assert(goal.edges)
  return {s,goal}
}
// The old tasks and new writer share no hidden reference. Each face
// group has its own simultaneous call sequence. Grading copies never drive it.
export function edit(s,j,undo=false,tick=n=>advance({pair:s.extra},n)){
  const message=wire(s,'radio',options),plan=propose(s,j,message.msg,undo)
  assert(plan&&message.confirm())
  const log=message.record()
  assert.equal(log.ticks,325)
  assert(log.sent===log.heard&&log.sent===log.echo&&log.sent===log.rechecked&&log.ack===1)
  tick(325);s.T=plan.T
  if(!undo)assert(aspect(s.T)<=9+1e-8)
  advanceAll(s,4096);tick(4096)
  return log.sent
}
export function guard(s,g,undo=false){
  const angles=widths(s),bounds=edges(angles),labels=undo?g.labels:g.requested
  const signed=d=>g.axes.every((z,k)=>observe(s,rotate(z,d*D)).response===labels[k])
  const bearing=angle(s.T.map(([x,y])=>x*cos(angles[0])+y*sin(angles[0])))
  const margin=min(...g.axes.map(z=>asin(abs(cos(angle(z)-bearing)))/D))
  const gain=gains(s,g),orig=undo?g.old.slice(0,2):g.edited
  const result={signs:+signed(0),safe:+(signed(5)&&signed(-5)&&margin>=5-tol),margin,
    width:+(payload(s.inner)===g.word),edge:bounds?adiff(bounds,g.edges):PI,
    gain:diff(orig,gain),base:adiff(angles,g.A),map:diff(s.T.flat(),(undo?g.undo:g.T).flat())}
  assert(result.signs&&(undo||result.safe)&&result.width&&max(result.edge,result.gain,result.base,result.map)<tol,JSON.stringify(result))
  return result
}
export function reference(s,goal){
  const a=structuredClone(s)
  assert.equal(edit(a,goal.j,false,()=>{}),goal.word)
  goal.edited=gains(a,goal);goal.T=a.T
  assert(diff(goal.old.slice(0,2).map((v,i)=>i===goal.j?-v:v),goal.edited)<tol)
  guard(a,goal)
  advanceAll(a,4096)
  assert.equal(edit(a,goal.j,true,()=>{}),goal.word)
  goal.undo=a.T
  guard(a,goal,true)
}
function install(s,h,layout){
  s.extra=startRows(2879914+h,3).map(z=>facePair('fixed',z,0).pair[0])
  const slots=[h%13,floor(h/13)%13]
  const fixture=(k,slot)=>slot?{x:(slot>6?1:-1)*.90,j:(slot-1)%6>=3?4:(slot-1)%6>0?3:2}:{x:k?-.25:.375,n:k?2:0}
  const a=layout==='inspector'?[encode(.375,0),encode(-.25,2),(h%2?32:27)*D]:
       [encodeInner(fixture(0,slots[0])),encodeInner(fixture(1,slots[1])),encodeOuter(slots)]
  s.extra.forEach((f,k)=>move(f,a[k]-extra(s)[k]))
  return a
}
const branch=s=>mod(s.extra[2].counter-s.pair[1].counter)
const inner=s=>read({pair:s.inner})[0]
const symbol=s=>[...read(s),branch(s),inner(s)]
function put(s,[p,c,v,i]){
  const x=s.extra[2],from=branch(s),before=x.counter
  const prev=inner(s),phi=mod((i??prev)-prev),innerDeg=phi===2?-120:120*phi
  const original=P.J(s.inner[1])
  if(phi)for(const f of [...s.inner,...s.extra.slice(0,2)])move(f,innerDeg*D)
  assert.equal(inner(s),i??prev)
  const innerJ=+(abs(original-P.J(s.inner[1]))>1e-10)
  const result=write(s,[p,c])
  const shift=4*mod((v??from)-from)
  x.counter=(x.counter+shift)%12
  assert.equal(x.counter%4,before%4)
  assert.equal(branch(s),v??from)
  return {...result,from,before,shift,post:x.counter,prev,innerDeg,innerJ}
}
const bounds=s=>60-abs(wrap(P.angle(s.pair[1])-third*read(s)[0]))/D
const words=(a,layout)=>layout==='inspector'?[decode(a[0]).n,decode(a[1]).n,+(abs(sin(a[2]))>=.5-1e-12)]:
      [...a.slice(0,2).flatMap(x=>{const {n,j}=readInner(x);return [n,j]}),...readOuter(a[2])]
const archive=text('../../NGI_13_20261226/guard/audit.csv').trim().split(/\r?\n/)
const header=archive.shift().split(',')
const old=archive.filter(r=>r.startsWith('shared,')).map(r=>Object.fromEntries(r.split(',').map((x,i)=>[header[i],x])))
assert.equal(old.length,192)
function test(source,g,h,layout,arm,first,last){
  const s=structuredClone(source),a=install(s,h,layout)
  const auditAux=()=>{
    const y=extra(s),e=adiff(y,a)
    assert(e<tol)
    assert.deepEqual(words(y,layout),words(a,layout))
    return e
  }
  const z=P.J(s.pair[1]),run=put(s,first),change1=abs(z-P.J(s.pair[1])),firstRead=symbol(s)
  let aux=auditAux()
  assert.equal(edit(s,g.j),g.word)
  assert.deepEqual(symbol(s),firstRead)
  const one=guard(s,g)
  assert(abs(one.margin-Number(old[h].pre_margin))<tol)
  aux=max(aux,auditAux())
  const before=P.J(s.pair[1]),again=put(s,last),change2=abs(before-P.J(s.pair[1])),secondRead=symbol(s)
  const two=guard(s,g)
  aux=max(aux,auditAux())
  advanceAll(s,4096);advance({pair:s.extra},4096)
  assert.deepEqual(symbol(s),secondRead)
  const three=guard(s,g)
  aux=max(aux,auditAux())
  assert.equal(edit(s,g.j,true),g.word)
  const after=guard(s,g,true)
  assert(abs(after.margin-Number(old[h].undo_margin))<tol)
  aux=max(aux,auditAux())
  assert.deepEqual(symbol(s),secondRead)
  for(const z of [...s.inner,...s.pair,...s.extra])assert.equal(z.m,0)
  const audit=[one,two,three,after],peak=k=>max(...audit.map(v=>v[k]))
  if(arm==='checked'){
    for(const [p,c,v] of [firstRead,secondRead])assert.equal(p,mod(v+c))
  }
  const result={h,index:g.index,layout,arm,word:g.word,
    fromP:run.a,fromC:run.b,firstP:firstRead[0],firstC:firstRead[1],firstDeg:run.deg,firstShift:run.ticks,
    p:secondRead[0],c:secondRead[1],deg:again.deg,shift:again.ticks,
    fromI:run.prev,firstI:firstRead[3],i:secondRead[3],firstDeg1:run.innerDeg,deg1:again.innerDeg,
    innerJ:run.innerJ+again.innerJ,fromV:run.from,firstV:firstRead[2],v:secondRead[2],firstShift6:run.shift,shift6:again.shift,
    c6a:run.before,c6b:run.post,c6c:again.before,c6d:again.post,c2a:run.prior,c2b:run.after,c2c:again.prior,c2d:again.after,
    signs:+audit.every(v=>v.signs),safe5:+audit.slice(0,3).every(v=>v.safe),
    minDeg:min(...audit.slice(0,3).map(v=>v.margin)),wordOK:+audit.every(v=>v.width),
    edge:peak('edge'),gain:peak('gain'),aux,base:peak('base'),map:peak('map'),
    originalMap:diff(s.T.flat(),[1,0,0,1]),rollback:after.gain,
    Jchanges:+(change1>1e-10)+(change2>1e-10),phaseRoom:bounds(s)}
  return result
}
export function measure(h){
  const {s,goal:g}=base(h)
  assert.equal(g.index,Number(old[h].index))
  reference(s,g)
  const counts=old[h].counts.split('-').map(Number)
  const k=counts.indexOf(min(...counts)),sorted=counts.toSorted((a,b)=>a-b)
  assert(sorted[1]-sorted[0]>14)
  const rows=[]
  for(const layout of ['inspector','voting']){
    const add=(...a)=>rows.push(test(s,g,h,layout,...a))
    add('phase',[(k+1)%3,null],[k,null])
    add('counter',[null,(k+1)%3],[null,k])
    add('agree',[(k+1)%3,(k+1)%3],[k,k])
    for(let p=0;p<3;p++)for(let c=0;c<3;c++){
      const step=h%9
      add('joint',[mod(p+floor(step/3)),mod(c+step)],[p,c])
      const x=mod(p+floor(step/3)),y=mod(c+step)
      add('twoPhase',[x,null,null,y],[p,null,null,c])
      add('twoCounters',[null,y,x],[null,c,p])
      add('checked',[mod(x+y),y,x],[mod(p+c),c,p])
    }
  }
  return rows
}
