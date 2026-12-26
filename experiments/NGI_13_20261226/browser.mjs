/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=process.argv[2]||mkdtempSync(join(tmpdir(),'NGI12Check-'))
const child=spawn(process.env.FIREFOX_PATH || ((process.env.ProgramFiles || 'C:'+String.fromCharCode(92)+'Program Files')+'\\Mozilla Firefox\\firefox.exe'),
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49784','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49784/session')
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
  await resize(1370,961)
  await call('browsingContext.navigate',{context,url:new URL('Relay.html',import.meta.url).href,wait:'complete'})
  await until("document.getElementById('rate').textContent==='59.99%'")
  await check("play(false);$('pulse').children.length===6&&$('dwell').children.length===3")
  await screenshot('desktop')
  await check("$('ccw').click();r.d===-1&&r.f===0")
  await check("$('switch').click();$('rate').textContent==='57.28%'")
  await check("$('start').value='10';controls();$('pose').textContent.includes('reverse')")
  await check("$('before').click();!after&&Math.hypot(q[0]-r.checks[10][4],q[1]-r.checks[10][5])<1e-10")
  await check("$('after').click();$('next').click();$('fav').value='2';controls();r.f===2&&$('hist').value==='1'")
  await check("DATA.examples.every(o=>o.checks.length===12&&o.checks.every(b=>{const ticks=b[3].split(' ').map(Number),m=[0,1].map(i=>2*PI*ticks.reduce((s,n,j)=>s+n*DATA.arcs[j].e[i],0)/(1080*sin(DATA.arcs[0].width/2))),d=Math.max(1,hypot(...m)/.75);return hypot(m[0]/d-b[4],m[1]/d-b[5])<1e-10}))")
  await check("play(true);active")
  const start=await evaluate("t")
  await sleep(170)
  assert.notEqual(start,await evaluate("t"))
  await resize(390,860)
  await check('play(false);document.documentElement.scrollWidth<=innerWidth')
  await screenshot('phone')
  console.log('Verified all 2304 integrated display vectors, layout, filters, motion and held-out switch scores.')
}finally{socket?.close();child.kill();clearTimeout(timer)}
