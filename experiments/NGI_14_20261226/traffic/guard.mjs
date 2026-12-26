// Adapted NGI 13 guard/study.mjs. Match its 192 occupied preparations and
// protected measurements. B carries the teaching exchange and live traffic.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {scale,rotate,aspect,startRows,make as facePair} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {make,local,teach,observe,propose,payload,advanceAll,wrap,move,D,angle} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {encode} from '../../NGI_10_20261225/angle/clock.mjs'
const {abs,min,max,PI,sin,cos,asin,hypot,sign}=Math
const tau=PI*2,hold=4096,t0=1e-9
const ds=designs(true)
const lines=readFileSync(new URL('../../NGI_08_20261225/evidence/fresh/clean.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const col=lines.shift().split(',').indexOf('valid')
const valid=lines.flatMap((line,i)=>+line.split(',')[col]?[i]:[])
const opts={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}

const maxdiff=(a,b)=>max(...a.map((x,i)=>abs(x-b[i])))
const angled=(a,b)=>max(...a.map((x,i)=>abs(wrap(x-b[i]))))
const all=s=>[...s.pair,...s.inner,...s.extra]
function wait(list,n){
 for(let i=0;i<n;i++)for(const z of list)free(z,'Z')
 for(const z of list)assert(z.m===0)
}
const gap=a=>local(a)
const gains=(s,axes)=>axes.map(v=>observe(s,v).gain)
const angles=s=>[gap(s.pair),gap(s.inner),...s.extra.map((z,i)=>local([z,i===2?s.pair[1]:s.inner[1]]))]
function prepareGuard(index,h){
 const {b,inside,group,j,labels,requested}=ds[index],{axes}=b
 const s=make([b.row,b.bearing,inside,.271+group])
 for(const [i,{k,t}] of b.lessons.entries()){
   const z=scale(axes[k],t)
   teach(s,z,observe(s,z).response!==labels[k]*sign(t),i)
 }
 const before=gains(s,axes)
 const grant=wire(s,'radio',opts),plan=propose(s,j,grant.msg)
 assert(plan&&grant.confirm())
 assert.equal(grant.record().ticks,325)
 s.T=plan.T
 advanceAll(s,hold)
 assert(aspect(s.T)<=9+1e-8)
 // Vary the two score registers and inspector angle across fixtures.
 s.extra=startRows(2879914+h,3).map(z=>facePair('fixed',z,0).pair[0])
 const init=[encode(.375,0),encode(-.25,2),(h%2?32:27)*D]
 s.extra.forEach((a,i)=>move(a,init[i]-angles(s)[i+2]))
 const A=angles(s),limits=recover(A[0],abs(A[1])/2,.5),word=payload(s.inner)
 assert(limits)
 const goal={axes,j,labels,requested,before,A,limits,word,expected:gains(s,axes),T:s.T.flat()}
 const post=audit(s,goal)
 assert(post.intact)
 return {s,goal}
}
function audit(s,g,undo=false){
 const A=angles(s),expected=undo?g.labels:g.requested
 const y=gains(s,g.axes),bounds=recover(A[0],abs(A[1])/2,.5)
 const edgeGap=bounds?angled(bounds,g.limits):PI
 const bearing=angle(s.T.map(([x,y])=>x*cos(A[0])+y*sin(A[0])))
 const margins=g.axes.map(z=>asin(abs(cos(angle(z)-bearing)))/D)
 const check=n=>g.axes.map((z,i)=>+(observe(s,rotate(z,n*D)).response===expected[i]))
 const signs=check(0),left=check(-5),right=check(5)
 const margin=min(...margins),width=+(payload(s.inner)===g.word)
 const phaseGap=angled(A.slice(0,2),g.A.slice(0,2)),registerGap=angled(A.slice(2),g.A.slice(2))
 const gainGap=undo?maxdiff(y.slice(0,2),g.before):maxdiff(y,g.expected)
 const signOK=+signs.every(Boolean)
 const marginOK=+(margin>=5-t0&&left.every(Boolean)&&right.every(Boolean))
 const intact=+(signOK&&width&&(undo||marginOK)&&max(phaseGap,registerGap,gainGap,edgeGap)<t0)
 return {signs:'s'+signs.join(''),left:'s'+left.join(''),right:'s'+right.join(''),signOK,marginOK,margin,width,phaseGap,registerGap,gainGap,edgeGap,intact,...Object.fromEntries(margins.map((m,k)=>['deg'+k,m]))}
}

import {prepare,live,orders,rules} from '../../NGI_09_20261225/six/six.mjs'
import {decode,mod,startAngle,pattern} from '../../NGI_13_20261226/orientation/receiver.mjs'
import {rng} from '../../NGI_13_20261226/common.mjs'
// 0/1 inner, 2/3 outer, 4/5 scores, 6 inspector. B = face 3.
function direction(z){
 const x=z.x[0]+z.x[1]+z.x[2],y=z.y[0]+z.y[1]+z.y[2]
 const v=[x,-.5*x+Math.sqrt(.75)*y,-.5*x-Math.sqrt(.75)*y]
 const [u,w]=v.toSorted((a,b)=>b-a)
 if(hypot(x,y)<1e-10 || u-w<1e-10)return -1
 return v.indexOf(u)
}
export function agree(s){
 const k=direction(s.pair[1])
 return k===mod(s.pair[0].counter-s.pair[1].counter,3)?k:-1
}
function writeBoth(s,counts){
 const [u,w]=counts.toSorted((a,b)=>a-b)
 const [a,b]=s.pair,q=direction(b),k=counts.indexOf(u)
 if(w-u<=14||q<0)throw Error('unresolved write')
 for(const z of [a,b,s.extra[2]])move(z,tau*(k-q)/3)
 a.counter=mod(a.counter+4*mod(k-a.counter+b.counter,3),12)
 assert.equal(agree(s),k)
}
export function enroll(row){
 const {h,fav,dir,tu,tv}=row,index=valid[Math.floor(valid.length*h/192)]
 const {s,goal}=prepareGuard(index,h)
 const [a]=prepare(rng(779911+541*h)()*tau,987331+13*h)
 const o=orders[h%12],b=s.pair[1],header=live(a,[b,s.pair[0]],rules.half,{...o,threshold:1e-8})
 wait([...s.inner,...s.extra],960)
 const train=pattern([tu,tv],startAngle(o),o.direction),bits=[]
 for(let n=0;n<360;n++){
   const enabled=train.some(z=>mod((n+.5)/360-z.rise)<z.length)
   const {h,v}=b
   link(a[0],b,enabled,'spring')
   bits.push(abs(springSignal(h,v,b.v,b.z))>1e-8)
 }
 wait([a[1],s.pair[0],...s.inner,...s.extra],360)
 const r=decode(header,bits)
 assert.equal(r.reason,'ok')
 assert.equal(r.o.start,o.start)
 assert.equal(r.o.direction,o.direction)
 writeBoth(s,r.ticks)
 const k=mod(fav-dir,3)
 wait(all(s),hold)
 assert.equal(agree(s),k)
 assert(audit(s,goal).intact)
 return {s,goal,index,k,header:header.join('-'),ticks:r.ticks.join('-')}
}
export function check(s,fixture,v){
 const {goal,k}=fixture
 const r=audit(s,goal)
 assert(r.intact)
 assert.deepEqual(s.T.flat(),goal.T)
 assert.equal(agree(s),k)
 assert(all(s).every(z=>z.m===0))
 v.checks++
 v.minMargin=min(v.minMargin,r.margin)
 for(const q of ['phaseGap','registerGap','gainGap','edgeGap'])v[q]=max(v[q],r[q])
}
export function undo(s,{goal,k}){
 const tx=wire(s,'radio',opts),p=propose(s,goal.j,tx.msg,true)
 assert(p&&tx.confirm())
 assert.equal(tx.record().ticks,325)
 wait(s.extra,tx.record().ticks)
 s.T=p.T
 wait(all(s),hold)
 const post=audit(s,goal,true)
 assert(post.intact)
 assert.equal(agree(s),k)
 return post.gainGap
}
