/* Optional offline browser smoke check. Use a separate temporary Firefox profile. */
import {spawn} from 'node:child_process'
import {existsSync,readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {setTimeout as sleep} from 'node:timers/promises'
import {mkdtempSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const profile=mkdtempSync(join(tmpdir(),'StackCheck-'))
console.log('Stack test output',profile)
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
  ['--headless','--no-remote','--profile',profile,'--remote-debugging-port','49959','about:blank'],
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
      socket=new WebSocket('ws://127.0.0.1:49959/session')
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
  const el=id=>'document.getElementById("tr'+id+'")'
  const waitUI=()=>until("document.getElementById('trScene')?.width>100 && document.getElementById('trRun').innerText.includes('samples')")
  const click=id=>evaluate(el(id)+'.click();true')
  const tap=selector=>evaluate('document.querySelector('+JSON.stringify(selector)+').click();true')
  const set=(id,value)=>evaluate(`{const e=${el(id)};e.value=${JSON.stringify(value)};e.dispatchEvent(new Event('input'));e.dispatchEvent(new Event('change'));true}`)
  const count=n=>check("document.querySelectorAll('#trLayerList .trsLayer').length==="+n)
  const narrow=async(w,h)=>{
    await resize(w,h);await sleep(280)
    await check('document.documentElement.scrollWidth<=innerWidth')
    await check(el("Scene")+".clientWidth>210")
  }
  await resize(1440,960)
  await navigate('#stack')
  await waitUI()

  const value=id=>evaluate(el(id)+'.valueAsNumber')
  const load=bytes=>evaluate(`{
    const file=${el("File")}, files=new DataTransfer()
    files.items.add(new File([${JSON.stringify(bytes)}],"stack.json",{type:"application/json"}))
    file.files=files.files;file.dispatchEvent(new Event("change"));true
  }`)
  const drag=async(dx,dy)=>{
    const [x,y]=JSON.parse(await evaluate(`{
      const r=${el('Scene')}.getBoundingClientRect()
      JSON.stringify([Math.round(r.x+.59*r.width),Math.round(r.y+.47*r.height)])
    }`))
    const move=(x,y)=>({type:'pointerMove',x,y,duration:40,origin:'viewport'})
    await call('input.performActions',{context,actions:[{type:'pointer',id:'mouse',parameters:{pointerType:'mouse'},
     actions:[move(x,y),{type:'pointerDown',button:0},move(x+dx,y+dy),{type:'pointerUp',button:0}]}]})
  }
  await click('Source')
  await until(el('Run')+".innerText.includes('Seed 24')")
  await check("document.getElementById('returnLab').classList.contains('trStacked')")
  await count(2)
  await screenshot('Stack')

  // Simulate a previous six-layer local draft in this disposable profile.
  const v1='triocta.return.stack.v1',v2='triocta.return.stack.v2'
  const snapshot=async()=>JSON.parse(await evaluate("localStorage.getItem('"+v2+"')"))
  await click('Six');await count(6)
  const old=await snapshot()
  delete old.grid;old.layers[1].name='Earlier six'
  old.layers[0].x=.921
  await evaluate(`{
    localStorage.clear()
    localStorage.setItem('${v1}',${JSON.stringify(JSON.stringify(old))});true
  }`)
  const reload=async()=>{await call('browsingContext.reload',{context,wait:'complete'});await waitUI()}
  await reload();await count(6)
  await check(el('Original')+".textContent.includes('6 layers')")
  await click('Six');await screenshot('GridSix')
  await check(el('Showing')+".textContent==='6 of 6 shown'")
  await click('Undo');assert.deepEqual(await snapshot(),old)
  await click('Redo');await count(6)
  await click('Cube');await count(27)
  const cube=await snapshot()
  assert.equal(cube.layers.filter(l=>l.torus&&l.kernel).length,27)
  assert.equal(new Set(cube.layers.map(l=>[l.x,l.y,l.z].join(','))).size,27)
  await check(el('Showing')+".textContent==='27 layers · 9 views'")
  await set('Seek',0)
  await until(el('HitReport')+".textContent.startsWith('0 hits')")
  await click('NextHit')
  await until(el('ImpactDetail')+".textContent.includes('14.477')")
  await check(el('HitReport')+".textContent.startsWith('18 hits')")
  await screenshot('Collision')
  await click('Plus')
  await screenshot('Deflection')
  await click('Impacts');await check(el('HitReport')+".textContent==='Original flights'")
  await set('SeedRadius',.08);await set('Bounce',.25)
  await click('Impacts')
  await until(el('HitReport')+".textContent.includes('hits')")
  await set('SeedRadius',.10);await set('Bounce',.90)
  await set('Seek',19)
  await screenshot('GridSide')
  await click('Overlap')
  await check(el('Rise')+".valueAsNumber===.73")
  await until(el('HitReport')+".textContent.includes('hits')")
  await click('NextHit')
  await until(el('ImpactDetail')+".textContent.includes('26.007')")
  await screenshot('Overlap')
  await click('Undo')
  await set('Seek',19)
  await click('Top');await screenshot('GridTop')
  await check(el('Showing')+".textContent==='27 layers · 9 views'")
  await click('Orbit');await screenshot('GridOblique')
  await check(el('Showing')+".textContent==='27 of 27 shown'")
  const timing=()=>evaluate(`{
    const next=${el('Plus')};next.click()
    const start=performance.now()
    for(let i=0;i<12;i++)next.click()
    Math.round((performance.now()-start)/12)
  }`)
  console.log('Draw milliseconds per frame, 27 layers oblique',await timing())
  await click('Side');console.log('Draw milliseconds per frame, side',await timing())
  await tap('[data-stackcam=group]')
  await check(el('Showing')+".textContent==='27 of 27 shown'")
  await tap('[data-stackcam=group]')
  await set('Plane','y:0');await check(el('Showing')+".textContent==='9 of 27 shown'")
  await screenshot('GridSlice')
  await set('Plane','z:0');await check(el('Showing')+".textContent==='9 of 27 shown'")
  await set('Plane','x:0');await check(el('Showing')+".textContent==='9 of 27 shown'")
  await set('Plane','');await click('Side')
  await set('Val_turn',30);await set('LayerName','Grid center')
  const active=(await snapshot()).active
  await set('Pitch',2.6);await set('Rise',1.45);await click('Build')
  const spaced=await snapshot()
  assert.equal(spaced.layers.find(q=>q.id===active).name,'Grid center')
  assert.equal(spaced.layers.find(q=>q.id===active).turn,30)
  assert.equal(spaced.grid.xy,2.6)
  assert.equal(spaced.grid.dz,1.45)
  assert.equal(Math.max(...spaced.layers.map(l=>l.x)),2.6)
  assert.equal(Math.max(...spaced.layers.map(l=>l.z)),1.45)
  await set('Nx',4);await check(el('Build')+'.disabled')
  await set('Ny',1);await click('Build');await count(12)
  await click('Cube');await reload();await count(27)
  await click('Original');assert.deepEqual(await snapshot(),old)
  assert.equal(await evaluate("localStorage.getItem('"+v1+"')"),JSON.stringify(old))
  await click('Undo');await count(27)
  await narrow(1150,805);await screenshot('GridNarrow')
  await narrow(390,880);await screenshot('GridPhone')
  await narrow(320,710)
  await narrow(1440,960);await click('Clear')

  await click('Side');await screenshot('StackSide')
  await click('Orbit');await tap('[data-trpreset=tower]');await screenshot('StackThree')
  await narrow(1140,810);await screenshot('StackNarrow')
  await narrow(810,980);await screenshot('StackTablet')
  await narrow(390,900);await screenshot('StackPhone')
  await evaluate("window.scrollTo(0,1350);true");await screenshot('StackPhoneEditing')
  await evaluate("window.scrollTo(0,0);true")
  await narrow(320,950);await screenshot('StackSmall')
  await narrow(1440,960)
  await click('Clear')
  await click('Add');await count(3);assert.equal(await value('Val_z'),2.16)
  await click('Down');assert.equal(await value('Val_z'),1.08)
  await click('Up');assert.equal(await value('Val_z'),2.16)
  await tap('#trLayerList .trsLayer:last-child button')
  await click('Copy');await count(4);assert.equal(await value('Val_z'),3.24)
  await set('LayerName','Baseline')
  await set('NewKind','torus');await set('Place','here');await click('Add')
  await check(el('Torus')+'.checked && !'+el('Kernel')+'.checked')
  assert.equal(await value('Val_z'),3.24)
  await click('Torus');await check('!'+el('Torus')+'.checked && '+el('Kernel')+'.checked')
  await click('Torus');await check(el('Torus')+'.checked && '+el('Kernel')+'.checked')
  await click('Delete');await count(4)
  await click('Undo');await count(5);await click('Redo');await count(4)
  await set('Space',.20);await click('SpaceAll')
  assert.equal(await value('Val_z'),1.80)
  await set('NewKind','kernel');await set('Place','under');await click('Add')
  assert.equal(await value('Val_z'),-3)
  await check('!'+el('Torus')+'.checked && '+el('Kernel')+'.checked')
  await click('Clear')
  await set('Slide_scale',1.38);assert.equal(await value('Val_scale'),1.38)
  await set('Val_scale',.75);assert.equal(await value('Slide_scale'),.75)
  await set('Val_tilt',35);await set('Val_roll',28);await set('Val_spin',-.5)
  await set('Val_opacity',.82);await set('Val_turn',-60);await set('Val_y',.21)
  await set('Val_offset',-100);await check(el('LayerNow')+".textContent.includes('Tick 0 ')")
  await set('Val_offset',4999);await check(el('LayerNow')+".textContent.includes('Tick 4999 ')")
  await set('Val_offset',2)
  await set('LayerName','<b>Test</b>')
  await check("!document.querySelector('#trLayerList span b')")
  await tap('#trLayerList .isActive button:last-child')
  await check(el('LayerNow')+".textContent.startsWith('Hidden')")
  await tap('#trLayerList .trsLayer:last-child button:last-child')
  await check("document.querySelectorAll('.trsLayer.isHidden').length===2")
  await click('Undo');await click('Undo')
  await click('Side');await tap('[data-trtool=move]')
  const z0=await value('Val_z')
  await drag(80,-58)
  assert((await value('Val_z'))>z0)
  assert((await value('Val_x'))>0)
  assert.equal(await value('Val_y'),.21)
  await click('Undo');assert.equal(await value('Val_z'),z0)
  await click('Top');await drag(50,40);assert.equal(await value('Val_z'),z0)
  assert((await value('Val_y'))>.21)
  await tap('[data-trtool=pan]');await drag(-31,-43);await click('Fit')
  await tap('[data-trtool=orbit]');await drag(80,-61)
  await click('InZoom');await click('OutZoom')
  await check(el('LayerTitle')+".textContent==='Layer 2'")
  await click('Save')
  const exportFile=join(profile,'TriOcta-stack.json')
  let bytes=''
  for(let t=0;t<50;t++){
    await sleep(100)
    if(existsSync(exportFile)){
      bytes=readFileSync(exportFile,'utf8')
      if(bytes.endsWith('}'))break
    }
  }
  assert(bytes,'No exported layout')
  const saved=JSON.parse(bytes)
  assert.equal(saved.layers[0].tilt,35)
  assert.equal(saved.layers[0].spin,-.5)
  await click('Clear');await count(2)
  await load('{"version":1,"layers":[]}');await until(el('EdStatus')+".textContent.includes('Choose')")
  await count(2);assert.equal(await value('Val_tilt'),0)
  await load(bytes);await until(el('EdStatus')+".textContent.includes('Loaded')")
  assert.equal(await value('Val_tilt'),35)
  await call('browsingContext.reload',{context,wait:'complete'})
  await waitUI();assert.equal(await value('Val_tilt'),35)
  for(const n of ['nested','opposed','cross']){
    await tap('[data-trpreset='+n+']');await screenshot('Stack-'+n)
  }
  await click('Clear')
  // Even in axial view, coincident layer labels must not hang the renderer.
  await click('Top')
  await load(JSON.stringify({version:1,active:27,layers:Array.from({length:27},(_,i)=>({...saved.layers[0],id:i+1}))}))
  await until("document.querySelectorAll('.trsLayer').length===27")
  await check(el('Add')+'.disabled && '+el('Copy')+'.disabled')
  await click('Clear');await click('Delete');await check(el('Delete')+'.disabled')
  await click('Torus');await tap('[data-stackcam=focus]');await screenshot('Kernel')
  await click('Undo')
  await click('Undo')
  await set('Seek',0);await click('Source');await until(el('Seek')+".value==='19'")
  await click('Play');await until(el('Seek')+'.valueAsNumber>19');await click('Play')
  const step=await value('Seek');assert(step>19)
  await click('Stack');await check("location.hash==='#return'")
  await check("!document.getElementById('returnLab').classList.contains('trStacked')")
  assert.equal(await value('Seek'),step)
  await click('Stack');await check("location.hash==='#stack'")
  assert.equal(await value('Seek'),step)
  await tap('[data-tab=observe]');await tap('[data-view=shell]');await screenshot('Observatory')
  await tap('#stackJump')
  await until("document.getElementById('returnLab').classList.contains('trStacked')")
  await waitUI();assert.equal(await value('Seek'),step)
  await check('document.getElementById("notice").hidden')
  assert.deepEqual(errors,[])
  console.log('Stack editor passed, captures in '+profile)
}finally{socket?.close();child.kill();clearTimeout(timer)}
