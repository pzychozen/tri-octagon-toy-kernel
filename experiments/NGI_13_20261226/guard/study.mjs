// Keep the timing writer independent of the protected angular registers.
// Frozen contacts, current spring residuals, and actual Z-mode free dynamics.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {free,prepared} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {rngFor,scale,rotate,aspect,startRows,make as facePair} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {make,local,teach,observe,propose,payload,advanceAll,wrap,move,D,angle} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {encode} from '../../NGI_10_20261225/angle/clock.mjs'
import {G} from '../../NGI_12_20261226/common.mjs'
import {clock} from '../../NGI_12_20261226/timing.mjs'
const {abs,min,max,PI,sin,cos,asin,acos,hypot,atan2,sign}=Math
const tau=PI*2,R=.75,period=360,hold=4096,t0=1e-9
const dist=([x,y],[u,v])=>hypot(x-u,y-v)
const {phase}=clock()
const ds=designs(true)
const lines=readFileSync(new URL('../../NGI_08_20261225/evidence/fresh/clean.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const col=lines.shift().split(',').indexOf('valid')
const valid=lines.flatMap((line,i)=>+line.split(',')[col]?[i]:[])
const opts={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const range=n=>Array.from({length:n},(_,i)=>i)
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
function prepare(index,h){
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
 const goal={axes,j,labels,requested,before,A,limits,word,expected:gains(s,axes)}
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
const ids=[3,10,0]
function eligible(P,i){
 for(let j=0;j<37;j++)if(j!==i&&j!==19&&G.dot(G.sub(P[j],P[i]),G.sub(P[j],P[19]))<=1e-11)return false
 return true
}
function edge(sign){
 let a=76,b=76+sign*80
 for(let j=0;j<50;j++){
  const m=(a+b)/2
  if(eligible(G.sites(m,.885),3))a=m;else b=m
 }
 return a*D
}
const lo=edge(-1),hi=edge(1),W=hi-lo
const psi=ids.map((_,i)=>(lo+hi)/2+i*tau/3)
const shares=w=>psi.map(a=>W/tau+sin(W/2)/PI*(w[0]*cos(a)+w[1]*sin(a)))
const winner=w=>{
 const y=shares(w),peak=max(...y)
 return y.map((q,i)=>peak-q<t0?i:'').join('')
}
const secondary=(w,fav)=>{
 const y=shares(w),gap=y[(fav+1)%3]-y[(fav+2)%3]
 return abs(gap)<t0?0:sign(gap)
}
// Learner boundary. Counts are recovered from local measurements only.
function reader(){
 const lengths=[];let on=false
 return {
   take(h,v,nextV,z){
     const active=abs(springSignal(h,v,nextV,z))>1e-8
     if(active&&!on)lengths.push(0)
     if(active)lengths[lengths.length-1]++
     on=active
   },
   read(){
     assert.equal(lengths.length,3)
     const v=[cos,sin].map(f=>lengths.reduce((a,n,i)=>a+tau*n/(period*3*sin(W/2))*f(psi[i]),0))
     return {lengths,w:scale(v,1/max(1,hypot(...v)/R))}
   }
 }
}
function transmit(s,row,shared,mask){
 const a=prepared('A',0,row.h%4,'Z')
 const b=shared?s.pair[1]:prepared('B',0,Math.floor(row.h/4)%4,'Z')
 const others=all(s).filter(z=>z!==b)
 const shadow=P.copy(s.pair[1]);let peak=0
 const shellDistance=()=>hypot(shadow.h-s.pair[1].h,shadow.v-s.pair[1].v)
 const receiver=reader()
 for(const flag of mask){
   const {h,v}=b
   link(a,b,flag,'spring')
   free(shadow,'Z')
   if(shared)peak=max(peak,shellDistance())
   receiver.take(h,v,b.v,b.z)
 }
 wait(others,period)
 const decoded=receiver.read()
 return {b,...decoded,peak,cutoff:shellDistance(),shadow,shellDistance}
}
function schedule(w){
 return range(period).map(n=>{
   const p=G.sites(phase((n+.5)/period,w)/D,.885)
   const count=ids.filter(i=>eligible(p,i)).length
   assert(count<=1)
   return count===1
 })
}
// The decoder uses only the two relative readings. Local measured phases use
// the same registered 3-panel readout as the guard, not a global bearing.
function write(b,w,reuse){
 const store=reuse||[P.copy(b),P.copy(b)]
 const alpha=angle(w),beta=acos(min(1,hypot(...w)/R))
 for(const [i,a] of store.entries())move(a,alpha+(i?-beta:beta)-local([a,b]))
 return [b,...store]
}
function read([ref,a,b]){
 const A=local([a,ref]),B=local([b,ref])
 return [cos,sin].map(f=>R*(f(A)+f(B))/2)
}
export const modes=[
 {name:'private'}, {name:'shared',shared:true}, {name:'overwrite',shared:true,reuse:true},
 {name:'private1',sigma:.001}, {name:'private5',sigma:.005}, {name:'private20',sigma:.020},
 {name:'shared1',sigma:.001,shared:true},
 {name:'privateCommon',sigma:.005,common:true}, {name:'sharedCommon',sigma:.005,common:true,shared:true},
 {name:'pairCommon',sigma:.005,common:true,shared:true,follow:'pair'},
 {name:'outerCommon',sigma:.005,common:true,shared:true,follow:'outer'},
 {name:'wholeCommon',sigma:.005,common:true,whole:true,shared:true}
]
function maintain(s,cells,mode,h){
 const extras=all(s).filter(a=>!cells.includes(a)),rng=rngFor(517191+9389*h)
 const flip=()=>rng()<.5?-1:1
 if(!mode.sigma){wait([...cells,...extras],hold);return}
 const joined=mode.whole?extras:mode.follow==='outer'?[s.pair[0],s.extra[2]]:mode.follow==='pair'?[s.pair[0]]:[]
 for(let tick=0;tick<hold;tick++){
   const q=mode.sigma*flip()
   for(const [i,cell] of cells.entries()){
     free(cell,'Z');move(cell,i===0||mode.common?q:mode.sigma*flip())
   }
   for(const other of joined){free(other,'Z');move(other,q)}
 }
 wait(extras.filter(a=>!joined.includes(a)),hold)
 assert([...extras,...cells].every(a=>a.m===0))
}
function rollback(s,cells,g){
 const more=cells.filter(z=>!all(s).includes(z))
 const gr=wire(s,'radio',opts),p=propose(s,g.j,gr.msg,true)
 const accepted=!!p&&gr.confirm()
 const ticks=gr.record().ticks
 wait([...s.extra,...more],ticks)
 if(accepted){
   s.T=p.T
   wait([...all(s),...more],hold)
 }
 return {accepted:+accepted,ticks,after:audit(s,g,true)}
}
const prefix=(letter,obj)=>Object.fromEntries(Object.entries(obj).map(([k,v])=>[letter+'_'+k,v]))
export function trial(row){
 const {h,tu,tv}=row
 const index=valid[Math.floor(valid.length*h/192)]
 const mask=schedule([tu,tv])
 const {s:prior,goal}=prepare(index,h)
 return modes.map(mode=>{
   const s=structuredClone(prior)
   const {b,lengths,w,peak,cutoff,shadow,shellDistance}=transmit(s,row,mode.shared,mask)
   assert.deepEqual(lengths,[row.n0,row.n1,row.n2])
   const before=audit(s,goal)
   assert(before.intact)
   const cells=write(b,w,mode.reuse?[s.pair[0],s.inner[0]]:null)
   const initial=read(cells),start=audit(s,goal)
   assert(dist(initial,w)<1e-10)
   if('u' in row)assert(dist(initial,[row.u,row.v])<1e-9,'compare root held copy '+h)
   maintain(s,cells,mode,h)
   const held=read(cells),end=audit(s,goal)
   wait([shadow],hold)
   const shellHold=shellDistance()
   const {accepted,ticks,after}=rollback(s,cells,goal)
   const undo=+(accepted&&after.intact)
   const finalDrift=dist(held,read(cells))
   const target=[tu,tv]
   const weighted=v=>shares(v).reduce((a,d,i)=>a+d*row['p'+i],0)
   const drift=dist(initial,held),r2=hypot(...initial)**2
   const predicted=mode.sigma&&!mode.common?(R*R/2+r2)*(1-cos(mode.sigma)**(2*hold)):0
   if(!mode.sigma||mode.common)assert(drift<t0)
   if(!mode.reuse&&(!mode.shared||!mode.sigma||mode.whole||mode.follow==='outer'))assert(start.intact&&end.intact&&undo)
   return {
    mode:mode.name,h,index,peak,cutoff,shellHold,counts:lengths.join('-'),initialError:dist(target,initial),drift,predicted,
    immediate:weighted(initial),held:weighted(held),newWinner:+(winner(initial)!==winner(held)),
    preferenceFlip:+(secondary(initial,row.fav)!==secondary(held,row.fav)),
    secondaryOK:+(secondary(held,row.fav)===row.dir),
    ...prefix('pre',before),...prefix('write',start),...prefix('hold',end),
    accepted,ticks,undo,...prefix('undo',after),finalDrift
   }
 })
}

