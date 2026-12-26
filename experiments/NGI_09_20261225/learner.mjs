// Participant-side algorithms. No world generator, guard tape or task labels.
import {make,startRows,rngFor,advance} from '../NGI_05_20261225/continuous/receiver.mjs'
import {local,wrap,move} from '../NGI_08_20261225/reader.mjs'
import {send,ack} from '../NGI_08_20261225/link/radio.mjs'
import assert from 'node:assert/strict'
export const methods=['follow','inspect','uncertain','stale','random','periodic','targeted','phase','two','pooled','shuffled','silent','frozen']
export const D=10,extra=2
const {cos,acos,abs,PI,round}=Math
const clamp=x=>Math.max(-1,Math.min(x,1))
const N=128
export function pair(row,bearing=0){
 const c=make('fixed',row,0)
 move(c.pair[0],bearing-local(c.pair))
 return c
}
export function memory(rows){
 const A=pair(rows[0],PI/2),B=pair(rows[1])
 const get=s=>wrap(local(A.pair)+s*local(B.pair))
 const read=s=>cos(get(s))
 function wait(n){advance(A,n);advance(B,n)}
 function write(s,y){
    const old=get(s),goal=clamp((7*cos(old)+y)/8)
    const d=wrap(acos(goal)-old)
    move(A.pair[0],d/2);move(B.pair[0],s*d/2)
 }
 return {read,wait,write}
}
// A separate, priced physical-link comparison. Two inner score pairs,
// one outer detector pair. Only an integer forecast and a binary report
// traverse the spring. No idle face is frozen during a transmission.
function remote(rows,disconnected){
 const cells=[pair(rows[0],PI/2),pair(rows[1],PI/2)],outer=pair(rows[2])
 const cell=s=>cells[+(s<0)]
 const read=s=>cos(local(cell(s).pair))
 const wait=n=>[...cells,outer].forEach(x=>advance(x,n))
 function forecast(s){
   const j=round(255*(1+read(s)))
   const frame=send(cell(s).pair,outer.pair,j,{})
   advance(cell(-s),frame.ticks)
   assert.equal(frame.word,j)
   return frame.word/255-1
 }
 function report(s,y){
   const reply=ack(outer.pair,cell(s).pair,y===1,{blocked:disconnected})
   advance(cell(-s),reply.ticks)
   if(reply.word===null)return false
   const z=local(cell(s).pair)
   move(cell(s).pair[0],wrap(acos(clamp((7*cos(z)+2*reply.word-1)/8))-z))
   return true
 }
 return {read,wait,forecast,write:report}
}
export function learner(name,h,seed,rows,stats){
 const radio=name==='relay'||name==='disconnected'
 const physical=name==='phase'||radio
 const cell=physical?(radio?remote(rows,name==='disconnected'):memory(rows)):null
 const cut=name==='disconnected'
 const alt=name==='shuffled',pooled=name==='pooled'
 const mix=rngFor(seed+5001*h+713),audit=rngFor(seed+191*h+522)
 const offset=[0,0],used=[false,false],surprise=[false,false],cnt=[0,0]
 const x=physical?null:[0,0]
 const read=s=>cell?cell.read(s):x[pooled?0:+(s<0)]
 let pending=null
 function offer(source,packet){
   assert(!pending)
   const s=alt?(mix()<.5?1:-1):source
   const k=+(s<0),p=pooled?0:k
   const before=read(-s),prior=read(s)
   let value=radio?cell.forecast(s):read(s)
   if(name==='rounded'||name==='muteRelay')value=round(255*(1+value))/255-1
   const pos=cnt[k]++%8
   const ambiguous=abs(value)<=.32+1e-12
   const trigger=surprise[p]
   let inspect=ambiguous||trigger
   if(['inspect','follow'].includes(name))inspect=name==='inspect'
   if(name==='uncertain'||name==='stale')inspect=ambiguous
   if(name==='silent')inspect=false
   if(name==='random'){
     if(pos===0)offset[k]=Math.floor(8*audit())
     inspect=offset[k]===pos
   }
   if(name==='periodic')inspect=pos===3
   if(name==='targeted'){
     if(pos===0)used[k]=false
     inspect=!used[k]&&(ambiguous||trigger||pos===7)
     if(inspect)used[k]=true
   }
   const guess=name==='follow'||value>=-1e-12?packet:-packet
   pending={s,k,p,inspect,packet,value,before,prior}
   return [value,+inspect,guess,+trigger,radio?175:0]
 }
 function outcome(action,arrived){
   assert(pending)
   const {s,k,p,inspect,packet,value,before,prior}=pending
   pending=null
   // Predict chosen-route success BEFORE observing the delayed arrival.
   const expected=(1+action*packet*value)/2
   const error=arrived-expected
   const y=action*packet*(2*arrived-1)
   const ticks=D+extra*inspect
   if(cell)cell.wait(ticks)
   const update=(name!=='stale'||inspect)&&(name!=='frozen'||cnt[k]<=24)
   if(update){
     if(cell)cell.write(s,y)
     else if(name!=='muteRelay')x[p]=(7*x[p]+y)/8
   }
   // One latched alarm per address. The physical relay keeps it at
   // the outer observer, including in the severed-return control.
   surprise[p]=update&&abs(error)>.6+1e-12
   if(cell){
     stats.cross=Math.max(stats.cross,abs(before-read(-s)))
     if(!cut)stats.update=Math.max(stats.update,abs(read(s)-(7*prior+y)/8))
   }
   return [expected,error,read(s),read(-s)]
 }
 function finish(){
   if(cell){
     const pre=[read(1),read(-1)]
     cell.wait(4096)
     stats.holds++
     stats.hold=Math.max(stats.hold,...[1,-1].map((s,i)=>abs(pre[i]-read(s))))
   }
   assert(!pending&&cnt[0]+cnt[1]===2*N)
 }
 return {offer,outcome,finish}
}
export function initial(seed,h){return startRows(seed+19*h,3)}
