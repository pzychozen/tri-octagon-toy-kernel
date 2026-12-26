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
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49783','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49783/session')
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
  await resize(1350,944)
  await call('browsingContext.navigate',{context,url:new URL('ThirtySeven.html',import.meta.url).href,wait:'complete'})
  await until("document.getElementById('count').innerText.length>0")
  await check("$('jump').click();$('badge').textContent==='OPEN'&&$('open').textContent==='24.94%'")
  await screenshot('scene')
  console.log(await evaluate("document.body.innerText.slice(0,630)"))
  await check("const a=$('choose').children; a[0].click();$('open').textContent==='13.96%'")
  await check("$('choose').children[4].click();$('open').textContent==='26.35%'")
  await check("$('near').click();$('jump').click();$('open').textContent==='36.55%' && $('badge').textContent==='OPEN'")
  await check("$('choose').children[2].click();$('target').textContent.includes('10') && parseFloat($('open').textContent)<20")
  await check("$('choose').children[3].click();parseFloat($('open').textContent)>34")
  await check("$('old').click();$('count').textContent==='69' && $('open').textContent==='0.00%'")
  await check("$('ball').click();$('next').click();$('top').click();$('sample').value==='1'&&tilt===90")
  await check("$('motion').click();running")
  const t0=await evaluate('tau');await sleep(125);assert.notEqual(await evaluate('tau'),t0)
  await check("$('motion').click();$('jump').click();!running")
  await resize(390,850);await check('document.documentElement.scrollWidth<=innerWidth')
  await screenshot('phone')
  console.log('Replays, controls, animation and mobile width verified')
}finally{socket?.close();child.kill();clearTimeout(timer)}
