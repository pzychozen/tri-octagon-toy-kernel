// Participant process. The test bank and scores live only in the parent.
// Each column is a new presentation round, followed by its correction bits.
// No row ever holds another row's clocks. Only grading can follow freeze.
import {checkMap,start,observe,advanceAll,disturb,lesson,edit,U} from './clock.mjs'
import assert from 'node:assert/strict'
let pool,cfg,stage='start',step=0,index=0
function meter(s){
  const {r,i}=observe({pair:s.pair,T:[[1,0],[0,1]]},U[0])
  return [r,i,...s.T.flat()] // transmitted outward only, no stored copy
}
function send(msg){process.send(msg)}
process.on('message',({cmd,data,policy})=>{
  assert.equal(stage,cmd)
  if(cmd==='start'){
    cfg=policy
    pool=data.map(params=>({s:start(params,cfg)}))
    stage='cue'
    return send('ready')
  }
  assert.equal(data.length,pool.length)
  if(cmd==='cue'){
    stage='correct'
    return send(pool.map((p,i)=>{
      if(p.failed)return 0
      p.z=data[i]
      return observe(p.s,p.z).response
    }))
  }
  if(cmd==='correct'){
    for(const [i,p] of pool.entries()){
      if(p.failed)continue
      assert.equal(typeof data[i],'boolean')
      if(!lesson(p.s,p.z,data[i],step,cfg))p.failed=step+1
      delete p.z
      advanceAll(p.s,step%2?4097:1)
    }
    stage=++step===4?'request':'cue'
    if(step===4){
      for(const {s,failed} of pool)if(!failed&&!cfg.six)assert.deepEqual(Object.keys(s),['pair','inner','T'])
    }
    return send(step===4?pool.map(p=>p.failed??meter(p.s)):'next')
  }
  if(cmd==='request'){
    const result=pool.map((p,i)=>{
      if(p.failed||p.done)return null
      const {s}=p,{j,shock,control}=data[i]
      assert(j===0||j===1)
      assert(!('z' in p))
      disturb(s,shock,cfg)
      const estimate=cfg.monitor?checkMap(s,cfg.repair):undefined
      const before=meter(s)
      const reply=edit(s,j,index&&cfg.undo?{...cfg,guard:0,cap:Infinity}:cfg,control)
      advanceAll(s,4096)
      if(cfg.undo&&!reply.ok)p.done=true
      return {reply,before,after:meter(s),estimate}
    })
    index++
    if(index===(cfg.rounds??(cfg.undo?2:1)))stage='frozen'
    return send(result)
  }
  assert.equal(cmd,'frozen')
  stage='closed'
  // Only now do withheld probes enter the process. No further commands.
  const answers=pool.map(({s,failed},i)=>failed?null:data[i].map(z=>{
    const o=observe(s,z)
    return [o.response,o.gain]
  }))
  pool=undefined
  process.send(answers,()=>process.disconnect())
})
