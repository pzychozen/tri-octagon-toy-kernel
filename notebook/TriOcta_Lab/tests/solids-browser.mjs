/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {existsSync,mkdtempSync,readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=mkdtempSync(join(tmpdir(),'SolidsCheck-'))
console.log('Solids test output',profile)
writeFileSync(join(profile,'user.js'),[
  'user_pref("gfx.webrender.software",true);',
  'user_pref("browser.startup.page",0);',
  'user_pref("browser.shell.checkDefaultBrowser",false);',
  'user_pref("browser.download.folderList",2);',
  'user_pref("browser.download.dir",'+JSON.stringify(profile)+');',
  'user_pref("browser.download.useDownloadDir",true);',
  'user_pref("browser.helperApps.neverAsk.saveToDisk","application/json");'
].join('\n'))
const errors=[]
const child=spawn('C:\\Program Files\\Mozilla Firefox\\firefox.exe',
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49969','about:blank'],
  {windowsHide:true,stdio:['ignore','ignore','pipe']})
child.stderr.on("data",data=>console.log(String(data).slice(0,180)))
let socket,seq=0
const waiters=new Map()
function call(method,params={}){
  const id=++seq
  return new Promise((resolve,reject)=>{
    waiters.set(id,{resolve,reject,method});socket.send(JSON.stringify({id,method,params}))
  })
}
const timer=setTimeout(()=>{child.kill();process.exit(1)},110000)
try{
  for(let i=0;i<40;i++){
    await sleep(250)
    try{
      socket=new WebSocket('ws://127.0.0.1:49969/session')
      await new Promise((res,rej)=>{socket.onopen=res;socket.onerror=rej});break
    }catch{socket=null}
  }
  assert(socket)
  socket.onmessage=msg=>{
    const r=JSON.parse(msg.data)
    if(r.type==='event'){if(r.params.level==='error'){errors.push(r.params.text);console.log(r.params.text)};return}
    const w=waiters.get(r.id)
    if(w){waiters.delete(r.id);if(r.error)w.reject(Error(w.method+" "+r.message));else w.resolve(r.result)}
  }
  await call('session.new',{capabilities:{alwaysMatch:{acceptInsecureCerts:false}}})
  await call('session.subscribe',{events:['log.entryAdded']})
  await sleep(650)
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

  const base=process.argv[2]||'http://127.0.0.1:49957/'
  const navigate=hash=>call('browsingContext.navigate',{context,url:base+hash,wait:'complete'})
  const tap=selector=>evaluate('document.querySelector('+JSON.stringify(selector)+').click();true')
  const get=id=>evaluate("document.getElementById('ps"+id+"').textContent")
  await resize(1440,960)
  await navigate('#solids')
  await until("document.getElementById('psCount')?.children.length===3")
  await check("document.querySelector('[data-tab=solids]').classList.contains('on')")
  await screenshot('Cube')
  // Use a real pointer to return to the central face after selecting a different one.
  const canvas="document.getElementById('psCanvas')"
  const [x,y]=JSON.parse(await evaluate(`{const r=${canvas}.getBoundingClientRect()
    JSON.stringify([Math.round(r.left+r.width*.5),Math.round(r.top+r.height*.5)])}`))
  const pointer=async(dx,dy)=>call('input.performActions',{context,actions:[
    {type:'pointer',id:'mouse',parameters:{pointerType:'mouse'},actions:[
      {type:'pointerMove',x,y,duration:30,origin:'viewport'},
      {type:'pointerDown',button:0},{type:'pointerMove',x:x+dx,y:y+dy,duration:60,origin:'viewport'},
      {type:'pointerUp',button:0}]}]})
  const face=await get('Face')
  await tap('#psNext')
  assert.notEqual(await get('Face'),face)
  await pointer(0,0)
  assert.equal(await get('Face'),face)
  await pointer(38,15)
  assert.equal(await get('Face'),face)
  await tap('#psAlign')
  await tap('#psReset')
  for(const [key,v,e,f] of [
    ['tetrahedron',4,6,4],['cube',8,12,6],['octahedron',6,12,8],
    ['icosahedron',12,30,20],['dodecahedron',20,30,12]
  ]){
    await tap('[data-solid='+key+']')
    assert.equal(await get('Count'),v+'Vertices'+e+'Edges'+f+'Faces')
    await tap('[data-display=dual]')
    await tap('#psPrev')
    await tap('#psAlign')
    await tap('[data-look=oblique]')
    await tap('[data-display=build]')
    if(key==='icosahedron')await screenshot('Golden')
    await tap('#psContact')
    assert.match(await get('Note'),/2 \/ 2 \/ 2/)
    if(key==='tetrahedron'){
      await screenshot('Seams')
      await tap('#psExport')
      const path=join(profile,'TriOcta-tetrahedron-60.json')
      for(let i=0;i<60&&!existsSync(path);i++)await sleep(100)
      const data=JSON.parse(readFileSync(path,'utf8'))
      assert.equal(data.solid,key)
      assert.equal(data.dual.vertices.length,f)
      assert.equal(new Set(data.panelContactVertices.flat()).size,3)
      assert(Math.abs(data.edgeLength-1)<1e-10)
    }
    await tap('#psShell')
  }
  await tap('[data-display=dual]')
  await tap('[data-turn="120"]')
  await tap('#psSpin')
  await tap('[data-tab=observe]')
  await check("location.hash!== '#solids'")
  await check("document.querySelector('#psSpin').getAttribute('aria-pressed')==='false'")
  await tap('#solidsJump')
  await until("!document.getElementById('solids').hidden")
  await until("location.hash==='#solids'")
  for(const [w,h] of [[1024,768],[800,960],[390,844],[350,680]]){
    await resize(w,h);await sleep(200)
    await check("document.documentElement.scrollWidth<=innerWidth")
    await check(canvas+".clientHeight>=300")
    if(w!==350)await screenshot('Layout'+w)
  }
  await tap('#psReset')
  assert.match(await get('Name'),/Cube/)
  await check('document.getElementById("notice").hidden')
  assert.deepEqual(errors,[])
  console.log('Solids controls, export, pointer picking and narrow layouts passed.')
}finally{socket?.close();child.kill();clearTimeout(timer)}
