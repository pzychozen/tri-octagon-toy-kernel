/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=process.argv[2]||mkdtempSync(join(tmpdir(),'TorusFocus-'))
const child=spawn('C:\\Program Files\\Mozilla Firefox\\firefox.exe',
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49837','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49837/session')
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
  const base=process.argv[3]||'http://127.0.0.1:49836/'
  await call('browsingContext.navigate',{context,url:base+'#focus',wait:'complete'})
  await until("document.getElementById('tfDrawing')?.width>10")
  await evaluate("let unused=0")
  await check("document.getElementById('tfState').innerText==='One local focus'")
  await check("document.getElementById('tfMap').getBoundingClientRect().top>document.getElementById('tfDrawing').getBoundingClientRect().bottom")
  await screenshot('TorusFocus')
  await check("document.getElementById('tfOppose').click();document.getElementById('tfProduct').textContent==='0.99000' && +document.getElementById('tfForceZ').textContent<0")
  await check("document.getElementById('tfFlip').click();document.getElementById('tfProduct').textContent==='0.99000' && +document.getElementById('tfForceZ').textContent>0")
  await evaluate("document.querySelector('.tfMag').scrollIntoView({block:'center'});true")
  await sleep(320)
  await check("document.getElementById('tfPostHits').textContent==='6 / 6'")
  await evaluate("document.getElementById('tfPostHits').scrollIntoView({block:'center'});true")
  await screenshot('Opposed')
  await check("document.getElementById('tfPolicy').value='badFirst';document.getElementById('tfPolicy').dispatchEvent(new Event('change'));document.getElementById('tfPostHits').textContent==='0 / 6'")
  await evaluate("document.getElementById('tfZero').click();document.getElementById('tfReset').scrollIntoView({block:'end'});true")
  await check("document.getElementById('tfMatch').click(); document.getElementById('tfShare').innerText==='99.986%'")
  await check("document.getElementById('tfSplit').click(); document.getElementById('tfSample').innerText==='#1063'")
  await check("document.getElementById('tfPlay').click();document.getElementById('tfOrbit').click();true")
  await sleep(500)
  await check("document.getElementById('tfTime').value>0&&document.getElementById('tfTime').value<800")
  await check(`(()=>{let s=document.getElementById('tfPreset');s.value='2';s.onchange({target:s});return document.getElementById('tfState').innerText==='Axial split'})()`)
  await screenshot('FocusSplit')
  await check("document.getElementById('tfTune').click();document.getElementById('tfKx').innerText===document.getElementById('tfKz').innerText")
  await check(`(()=>{let s=document.getElementById('tfPreset');s.value='8';s.onchange({target:s});return document.getElementById('tfState').innerText==='Geometry only'})()`)
  await screenshot('Sketch')
  await check("document.getElementById('tfReset').click();true")
  await resize(390,890)
  await sleep(270)
  await screenshot('FocusMobile')
  await check("document.documentElement.scrollWidth<=390")
  await resize(1360,870)
  await check(`document.querySelector('[data-tab=observe]').click();document.getElementById('focus').hidden`)
  await check(`document.querySelector('[data-tab=focus]').click();!document.getElementById('focus').hidden`)
  await sleep(300)
  await screenshot('Desktop')
  console.log('Passed',profile)
}finally{socket?.close();child.kill();clearTimeout(timer)}
