/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=process.argv[2]||mkdtempSync(join(tmpdir(),'NGI14Check-'))
const child=spawn(process.env.FIREFOX_PATH || ((process.env.ProgramFiles || 'C:'+String.fromCharCode(92)+'Program Files')+'\\Mozilla Firefox\\firefox.exe'),
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49785','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49785/session')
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
  await resize(1370,960)
  await call('browsingContext.navigate',{context,url:new URL('Nine.html',import.meta.url).href,wait:'complete'})
  await check("!!$('clock').children.length")
  await screenshot('desktop')
  await check(`bank.every(m=>{
    $('mode').value=m;$('mode').onchange()
    return [...$('matrix').querySelectorAll('button')].every(btn=>{
      btn.click();$('hold').click()
      return read(f,m)?.join('')===btn.dataset.id&&drift(old,f)<1e-10
    })
  })`)
  await check("$('mode').value='checked';$('mode').onchange();$('lag').click();!read(f,mode)")
  await check("$('reset').click();$('turn').click();!read(f,mode)")
  await check("$('reset').click();$('together').click();$('verdict').innerText.includes('Wrong')")
  await check("$('reset').click();$('step').click();$('play').click();time===1")
  await until('time>1');await evaluate('play(false)')
  await check("$('mode').value='bridge';$('mode').onchange();$('all').click();$('hold').click();$('verdict').innerText==='Pair intact'")
  await check("$('turn').click();$('verdict').innerText.includes('Wrong')")
  await resize(390,910)
  await check("document.documentElement.scrollWidth<=390")
  await screenshot('mobile')
  console.log('Checked 36 pairs after hold, clock controls, fault cases and viewport widths.')
}finally{socket?.close();child.kill();clearTimeout(timer)}
