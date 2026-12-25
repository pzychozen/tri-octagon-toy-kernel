/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
const [profile,port='49739',mode='test']=process.argv.slice(2)
assert(profile && /^\d+$/.test(port))
const child=spawn('C:\\Program Files\\Mozilla Firefox\\firefox.exe',
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49741','about:blank'],
  {windowsHide:true,stdio:['ignore','ignore','pipe']})
child.stderr.on("data",data=>console.log(String(data).slice(0,180)))
let socket,seq=0
const waiters=new Map()
function call(method,params={}){
  const id=++seq
  return new Promise((resolve,reject)=>{
    waiters.set(id,{resolve,reject});socket.send(JSON.stringify({id,method,params}))
  })
}
const timer=setTimeout(()=>{child.kill();process.exit(1)},mode==='portal'?115000:65000)
try{
  for(let i=0;i<40;i++){
    await sleep(250)
    try{
      socket=new WebSocket('ws://127.0.0.1:49741/session')
      await new Promise((res,rej)=>{socket.onopen=res;socket.onerror=rej});break
    }catch{socket=null}
  }
  assert(socket)
  socket.onmessage=msg=>{
    const r=JSON.parse(msg.data)
    if(r.type==='event'){if(r.params.level==='error')console.log(r.params.text);return}
    const w=waiters.get(r.id)
    if(w){waiters.delete(r.id);if(r.error)w.reject(Error(r.message));else w.resolve(r.result)}
  }
  await call('session.new',{capabilities:{alwaysMatch:{acceptInsecureCerts:false}}})
  await call('session.subscribe',{events:['log.entryAdded']})
  const {context}=await call('browsingContext.create',{type:'tab',background:false})
  const evaluate=async expression=>{
    const response=await call('script.evaluate',{target:{context},expression,awaitPromise:true})
    if(response.type==="exception")throw Error(response.exceptionDetails.text)
    return response.result.value
  }
  async function until(expr){
    for(let i=0;i<120;i++){if(await evaluate(expr))return;await sleep(200)}
    throw Error('Timed out '+expr+" "+await evaluate("document.body.innerText.slice(-650)"))
  }
  const resize=(width,height)=>call('browsingContext.setViewport',{context,viewport:{width,height}})
  const screenshot=async file=>{
    await sleep(320)
    const data=await call('browsingContext.captureScreenshot',{context})
    writeFileSync(profile+'/'+file+'.png',Buffer.from(data.data,'base64'))
  }
  await resize(1340,930)
  await call('browsingContext.navigate',{context,url:new URL('./viewer.html',import.meta.url).href,wait:'complete'})
  const get=id=>evaluate('document.getElementById("'+id+'").innerText')
  const choose=(id,v)=>evaluate('document.getElementById("'+id+'").value="'+v+'";draw()')
  assert.match(await get('cards'),/90.48%/)
  await screenshot('recovery')
  await choose('noise','1e-9')
  assert.match(await get('cards'),/53.03%/)
  await choose('case','ZZp')
  assert.match(await get('count'),/1024 unresolved/)
  await choose('case','IZ')
  await evaluate("document.getElementById('tilt').click()")
  assert.match(await get('late'),/75.88%/)
  await screenshot('orientation')
  await choose('clocks','independent')
  await choose('case','ZZ')
  assert.match(await get('late'),/87.60%/)
  await resize(390,844)
  for(const view of ['trace','tilt']){
    await evaluate('document.getElementById("'+view+'").click()')
    await sleep(120)
    assert(await evaluate('document.documentElement.scrollWidth<=innerWidth+1'))
  }
  console.log('Offline report checks passed.')
}finally{
  socket?.close()
  child.kill()
  clearTimeout(timer)
}
