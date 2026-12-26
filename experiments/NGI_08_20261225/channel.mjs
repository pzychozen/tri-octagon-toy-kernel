// Plant and sender. The listener gets observations and a callable echo path.
// The truth fields leave via diagnostics only after the decision.
import {spin,three} from './spin.mjs'
import {send,ack} from './link/radio.mjs'
import {live as direct} from './natural/local.mjs'
import {markedLive} from './natural/marked.mjs'
import {echo} from './natural/echo.mjs'
import {asyncLive} from './natural/duplex.mjs'
import {live as baseline} from '../NGI_07_20261225/gate/spring.mjs'
import {local,move,payload,unpack,advanceAll,D} from './reader.mjs'
const pi=Math.PI
function countMessage(x){
  if(x.k===null)return null
  return {k:x.k,error:x.error,tag:x.sign||0,j:Math.max(1,Math.round(x.k*510/pi))}
}
export function wire(s,channel,opt,transform){
 const encodeReturn=x=>transform?(106*x+318)%625:x
 const i=s.inner,o=s.pair
 let ticks=0,reply=null,grant=null,reheard=null
 const time=frame=>(ticks+=frame.ticks,frame)
 let heard,msg,analog=null
 if(channel==='numbers'){
   advanceAll(s,150)
   ticks=150;msg=null
 }else if(channel==='spin'||channel==='three'){
   analog=time((channel==='spin'?spin:three)(i,o,opt.natural))
   msg=countMessage(analog)
 }else if(channel==='base'){
   const x=time(baseline(i,o,8,{spacing:3}))
   const j=x.count>0?Math.round((x.count+(opt.one||0))/3)-1:-1
   msg=j>=0&&j<=255?{j,tag:0}:null
 }else if(channel==='ping'||channel==='marked'){
   const x=time(channel==='ping'?echo(i,o,opt.natural):markedLive(i,o,opt.natural))
   analog=x;msg=countMessage(x)
 }else if(channel==='fixed'||channel==='double'){
   const x=time(channel==='fixed'?direct(i,o,opt.natural):asyncLive(i,o,opt.natural))
   analog=x;msg=countMessage(x)
 }else{
   heard=time(send(i,o,payload(i),opt.forward))
   msg=unpack(heard.word)
 }
 const confirm=()=>{
   // The next opening starts a reverse frame. Only the decoded integer
   // crosses back, not the original state. Reread the inner local pair.
   if(!heard||heard.word===null)return false
   if(reply)throw Error('duplicate echo')
   reply=time(send(o,i,encodeReturn(heard.word),opt.reverse))
   reheard=payload(i)
   grant=time(ack(i,o,reply.word===encodeReturn(reheard),opt.ack))
   return grant.word===1
 }
 const record=()=>({ticks,analog,sent:i&&channel==='radio'?payload(i):null,heard:heard?.word??null,echo:reply?.word??null,
    ack:grant?.word??null,rechecked:reheard,counts:heard?.counts??[],echoCounts:reply?.counts??[]})
 return {heard,msg,confirm,record}
}
export function inject(s,v){
 for(const f of s.pair)move(f,v.body)
 if(s.inner)for(const f of s.inner)move(f,v.common)
 if(v.outer)move(s.pair[0],v.outer*D)
 if(v.flip)move(s.inner[0],-2*local(s.inner))
 if(v.width)move(s.inner[0],v.width*D)
 if(v.whole)s.T=s.T.map(([x,y])=>[x*Math.cos(v.whole*D)-y*Math.sin(v.whole*D),x*Math.sin(v.whole*D)+y*Math.cos(v.whole*D)])
 if(v.map){
  const [x,y]=s.T[0],t=v.map*D
  s.T=[[x*Math.cos(t)-y*Math.sin(t),x*Math.sin(t)+y*Math.cos(t)],s.T[1]]
 }
}
