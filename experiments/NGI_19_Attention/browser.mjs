/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=process.argv[2]||mkdtempSync(join(tmpdir(),'ReturnCheck-'))
const firefox=process.env.FIREFOX_BIN||(process.platform==='win32'?join(process.env.ProgramFiles,'Mozilla Firefox','firefox.exe'):'firefox')
const child=spawn(firefox,
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49843','about:blank'],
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
const timer=setTimeout(()=>{child.kill();process.exit(1)},65000)
try{
  for(let i=0;i<40;i++){
    await sleep(250)
    try{
      socket=new WebSocket('ws://127.0.0.1:49843/session')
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
  const check=async s=>assert(await evaluate(s),s)
  await resize(1440,995)
  await call('browsingContext.navigate',{context,url:new URL('Listen.html',import.meta.url).href,wait:'complete'})
  await until("document.getElementById('desc').textContent.includes('163')")
  await check("document.getElementById('desc').textContent.includes('174')")
  await check("document.getElementById('result').textContent.includes('+116')")
  await screenshot('Probe')
  const choose=(id,key)=>evaluate('(()=>{const el=document.getElementById("'+id+'"); el.value="'+key+'";el.dispatchEvent(new Event("change"));return true})()')
  await choose('slot','6')
  await check("document.getElementById('desc').textContent.includes('187') && document.getElementById('desc').textContent.includes('198')")
  await choose('noise','late1e-9')
  await check("document.getElementById('alarm').textContent.includes('Missed1,547')")
  await choose('angle','120')
  await check("document.getElementById('letters').textContent.includes('lower B · 55')")
  await choose('scope','all')
  await check("document.getElementById('readout').textContent.includes('2,846')")
  await choose('test','relative')
  await check("document.getElementById('readout').textContent.includes('40,761')")
  await evaluate("window.scrollTo(0,document.body.scrollHeight);true")
  await screenshot('Trials')
  await resize(390,880);await sleep(250)
  await check("document.documentElement.scrollWidth<=390")
  console.log("Viewer passed",profile)
}finally{socket?.close();child.kill();clearTimeout(timer)}
