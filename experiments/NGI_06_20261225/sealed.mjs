// Receiver-only worker. No design, case key, tape, label, expected response,
// history, oracle, or test vector goes into the decision. Probe access opens
// after the write/refusal and hold. At that point editing is disabled.
import {parentPort as port} from 'node:worker_threads'
import assert from 'node:assert/strict'
import {start,observe,teach,finish,propose,commit,tick,recall,input} from './memory.mjs'
let state,cue,stage='reset',count
const emit=x=>port.postMessage(x)
const read=()=>input.map(u=>observe(state,u).gain)
port.on('message',v=>{
  switch(stage){
    case 'reset': {
      const [outer,bearing,inner,offset]=v
      state=start(outer,bearing,inner,offset,'edges')
      count=0
      stage='lesson'
      return emit('ready')
    }
    case 'lesson':
      cue=v
      stage='correction'
      return emit(observe(state,cue).response)
    case 'correction': {
      assert.equal(typeof v,'boolean')
      assert.equal(teach(state,cue,v),'ok')
      cue=undefined
      tick(state,1)
      if(++count%2===0)tick(state,4096)
      if(count===4){
        assert(finish(state))
        count=undefined
        stage='edit'
      }else stage='lesson'
      return emit(stage)
    }
    case 'edit': {
      assert(v===0||v===1)
      assert.deepEqual(Object.keys(state),['pair','inner','T','kind'])
      assert.equal(cue,undefined)
      assert.equal(count,undefined)
      const initial=read()
      const preview=propose(state,v,recall(state))
      tick(state,1)
      const p=propose(state,v,recall(state))
      assert.equal(!!preview,!!p)
      commit(state,p)
      tick(state,4096)
      stage='score'
      return emit({initial,final:read(),accepted:!!p,ratio:p?.r??0})
    }
    case 'score': {
      const scores=v.map(u=>observe(state,u))
      state=undefined
      stage='reset'
      return emit(scores)
    }
  }
})
