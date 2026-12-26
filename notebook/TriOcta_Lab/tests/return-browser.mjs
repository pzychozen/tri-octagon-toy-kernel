/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=process.argv[2]||mkdtempSync(join(tmpdir(),'ReturnCheck-'))
const child=spawn('C:\\Program Files\\Mozilla Firefox\\firefox.exe',
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49841','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49841/session')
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
  const base=process.argv[3]||'http://127.0.0.1:49839/'
  await call('browsingContext.navigate',{context,url:base+'#return',wait:'complete'})
  await until("document.getElementById('trScene')?.width>100&&document.getElementById('trPackets').innerText.includes('98.48')")
  const e=(id)=>'document.getElementById("tr'+id+'")'
  const click=async id=>evaluate(e(id)+'.click();true')
  await click('Source')
  await until(e('Run')+'.innerText.includes("Seed 24")')
  await sleep(460)
  await screenshot('Return')
  await check(e('Event')+'.innerText.includes("reversal")')
  await check(e('Balance')+'.innerText==="0"')
  await click('Flip')
  await click('Play');await sleep(350);await click('Play')
  await click('Shared')
  await check(e('Fraction')+'.textContent.startsWith("0 windows")')
  await click('Miss')
  await check(e('Warning')+'.textContent.includes("0.00%")')
  await click('Standard')
  await check(e('Fraction')+'.textContent.startsWith("12 windows")')
  for(const mode of ['direct','rotate','selected','exchange']){
   await evaluate('document.querySelector("[data-trmode='+mode+']").click();true')
   await check(e('Balance')+'.textContent==="0"')
  }
  await check(e('Pairing')+'.textContent.includes("74 redirected")')
  await click('Shift')
  await check(e('Pairing')+'.textContent.includes("489 newly eligible")')
  await check(e('Effect')+'.textContent.includes("1576")')
  await click('Base')
  await check(e('Pairing')+'.textContent.includes("0 newly eligible")')
  await click('Top');await click('Plus');await click('Jump')
  await evaluate(e('Bench')+'.scrollIntoView({block:"center"});true')
  await screenshot('Recognition')
  await evaluate(e('trial')+'.value="capped";'+e('trial')+'.dispatchEvent(new Event("change"));true')
  await check(e('Packets')+'.textContent.includes("56.33")')
  await evaluate('document.querySelector("[data-test=parity]").click();true')
  await check(e('Threshold')+'.innerText==="0.995"')
  await click('Reset')
  await resize(390,880);await sleep(300);await evaluate('window.scrollTo(0,0);true')
  await screenshot('Mobile')
  await check('document.documentElement.scrollWidth<=390')
  await evaluate("document.querySelector('[data-tab=observe]').click();true")
  await check("document.getElementById('returnLab').hidden")
  console.log('Viewer passed',profile)
}finally{socket?.close();child.kill();clearTimeout(timer)}
