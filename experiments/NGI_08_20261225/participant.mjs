// No layouts, evaluator, expected answers, counters of successful repairs,
// or fault instructions enter the controller. Live faces stay in the plant.
import {make,teach,advanceAll,observe,estimate,bearing,move,propose,U,angle,apply} from './reader.mjs'
import {wire,inject} from './channel.mjs'
import {aspect} from '../NGI_05_20261225/continuous/receiver.mjs'
import {audit,centerMap} from './repair/guard.mjs'
import {context,choose} from './choice.mjs'
import assert from 'node:assert/strict'
let cfg,states,stage='start',h=0,r=0
const reply=m=>process.send(m)
function readout(s){
 const u=observe({pair:s.pair,T:[[1,0],[0,1]]},U[0])
 return [u.r,u.i,...s.T.flat()]
}
function decide(o,request,type,{heard,msg,confirm}){
 const m=bearing(o),p=angle(o.T[0]),d=Math.cos(p-angle(apply(o.T,U[1])))
 const undo=type==='undo'
 const base={action:'keep',key:'none',written:false,delta:null}
 if(o.inner&&!msg)return {...base,reason:'unreadable'}
 const check=type==='probe'||undo
 let delta=null,reason='none'
 if(check){
   if(cfg.veto){
     const t=audit(m,o.T,msg,cfg.center?{mode:'center'}:{})
     delta=t.delta;reason=t.reason
   }else{
     delta=estimate(m,o.T,msg?.tag);reason=delta==null?'outside':'signed'
   }
   if(delta==null||Math.abs(d-.5)>1e-8)return {...base,reason}
 }
 const key=heard?context(m,msg.tag,heard):'local'
 if(cfg.screen&&!check&&!propose(o,request,msg))return {...base,key,reason:'geometry'}
 const act=heard?choose(cfg.policy,key,cfg.table):'trust'
 if(act==='keep')return {...base,key,reason:'policy'}
 if(act==='ask'&&!confirm())return {...base,key,action:act,reason:'unconfirmed'}
 if(check){
    move(o.pair[0],-delta)
    if(!undo)return {...base,key,action:act,reason,delta}
 }
 const t=propose(o,request,msg,undo)
 if(!t)return {...base,key,action:act,reason:'geometry',delta}
 o.T=cfg.center&&!undo?centerMap(m,msg.j,t.T):t.T
 assert(o.T)
 return {action:act,key,reason:'write',delta,written:true,aspect:aspect(o.T),r:Math.hypot(...o.T[0])/Math.hypot(...apply(o.T,U[1]))}
}
process.on('message',({cmd,data,config})=>{
 assert.equal(stage,cmd)
 if(cmd==='start'){
   cfg=config
   states=data.map(args=>({s:make(args,cfg.channel==='numbers')}))
   stage='cue';return reply(true)
 }
 assert.equal(data.length,states.length)
 if(cmd==='cue'){
   stage='bit'
   return reply(states.map((v,i)=>{v.z=data[i];return observe(v.s,v.z).response}))
 }
 if(cmd==='bit'){
   for(const [i,v] of states.entries()){
     assert.equal(typeof data[i],'boolean')
     teach(v.s,v.z,data[i],h); delete v.z
   }
   stage=++h<4?'cue':'edit'
   return reply(h===4?states.map(v=>readout(v.s)):true)
 }
 if(cmd==='edit'){
   const out=states.map((v,i)=>{
     if(v.stopped)return null
     const {s}=v,{plant,j}=data[i]
     assert(!('z' in v)&&(j===0||j===1))
     const prior=readout(s)
     inject(s,plant)
     const before=readout(s)
     const ch=wire(s,cfg.channel,plant,cfg.transform)
     const o={pair:s.pair,T:s.T,inner:!!s.inner}
     if(!s.inner){o.l=s.l;o.r=s.r}
     const t=decide(o,j,cfg.tasks[r],{heard:ch.heard,msg:ch.msg,confirm:ch.confirm})
     s.T=o.T
     const log=ch.record()
     advanceAll(s,4096)
     if(cfg.onlyFirst&&r===0&&!t.written)v.stopped=true
     return {prior,before,after:readout(s),t,log}
   })
   if(++r===cfg.tasks.length)stage='frozen'
   return reply(out)
 }
 assert.equal(cmd,'frozen')
 stage='closed'
 const out=states.map(({s},i)=>data[i].map(z=>observe(s,z).response))
 states=null
 process.send(out,()=>process.disconnect())
})
