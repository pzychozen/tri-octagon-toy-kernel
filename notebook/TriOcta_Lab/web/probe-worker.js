import {input,build,study} from './probe-math.js'
self.onmessage=({data:d})=>{
  try{
    const out=d.study?study(d.study):build(input(d.buf,d.january),d.p,d.original)
    const buffers=new Set()
    function collect(a){
      if(ArrayBuffer.isView(a))buffers.add(a.buffer)
      else if(a&&typeof a==='object')for(const item of Object.values(a))collect(item)
    }
    collect(out);self.postMessage(out,[...buffers])
  }catch(e){self.postMessage({error:e.message})}
}
