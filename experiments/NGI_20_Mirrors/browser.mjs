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
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49850','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49850/session')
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
  const url=process.argv[3]||new URL('Rhombi.html',import.meta.url).href
  if(url.startsWith('http://127.0.0.1:')){
    await call('browsingContext.navigate',{context,url:new URL('/#cube',url).href,wait:'complete'})
    await until("!!document.getElementById('cuRhombi')")
    await check("['cuPins','cuRhombi'].every(id=>typeof document.getElementById(id).onclick==='function')")
    await screenshot('LocalLab')
  }
  await call('browsingContext.navigate',{context,url,wait:'complete'})
  const click=async key=>evaluate("document.querySelector("+JSON.stringify(key)+").click();true")
  const choose=async (k,v)=>evaluate("(()=>{const el=document.getElementById('"+k+"');el.value='"+v+"';el.dispatchEvent(new Event('input'));return true})()")
  const has=(k,val)=>check("document.getElementById('"+k+"').textContent.includes('"+val+"')")
  await has('contact','3 faces');await has('readout','2 rims · 4 hits')
  await screenshot('Rhombi')
  await click('[data-view="face"]');await click('[data-size=".82"]')
  await has('summary','filled lens intersects');await has('readout','0 rims')
  await screenshot('Slice')
  await click('[data-size=".84"]');await click('[data-angle="28.5"]')
  await has('contact','3 edges');await has('readout','1 rim · 2 hits')
  await click('[data-view="top"]');await choose('width','200');await click('[data-angle="30"]')
  await has('edge','81.650')
  await choose('fit','nested');await has('contact','Clear')
  await click('#play');await sleep(250);await click('#play')
  await check("Number(document.getElementById('dial').value)>30")
  await click('#showTrack')
  await has('depart','Upper C');await has('due','Upper C  #142');await has('verdict','received')
  await screenshot('Pins')
  await choose('slip','1');await has('slipN','1 tick');await has('diagnosis','Conflict detected')
  await choose('slip','0');await has('diagnosis','Flight #142');await has('possible','1 / 15')
  await click('[data-time="16"]');await has('verdict','blocked')
  await click('#focus');await sleep(160);await click('#go');await has('tick','142')
  await click('#showPair');await has('returnsTable','11,690');await has('phaseOut','change 0°')
  await choose('mode','opposed');await has('phaseOut','-180°')
  await choose('cohort','14');await has('returnsTable','12,944')
  await screenshot('Phase')
  await resize(390,880);await sleep(230)
  for(const v of ['showPair','showTrack','showGeo']){
    await click('#'+v);await sleep(100)
    await check("document.documentElement.scrollWidth<=390")
  }
  console.log("Viewer passed",profile)
}finally{socket?.close();child.kill();clearTimeout(timer)}
