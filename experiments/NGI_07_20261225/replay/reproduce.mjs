import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {createHash} from 'node:crypto'
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
const here=import.meta.dirname
const toy=resolve(here,'../../..')
const ngi=resolve(here,'../../NGI_05_20261225')
const read=p=>readFileSync(resolve(here,p),'utf8').replaceAll('\r\n','\n').trimEnd()
const sha=s=>createHash('sha256').update(s).digest('hex')
const pins=JSON.parse(read('../../NGI_06_20261225/replay/sources.json'))
for(const [key,pin] of Object.entries(pins))if(key.startsWith('../../'))assert.equal(sha(read(key)),pin,key)
const src=read('../NGI_07.md').split('// BEGIN PILOT\n')[1].split('// END PILOT')[0].trimEnd()
assert.equal(sha(src),'4f0ca2a6d049739279a9d0b98424f99eeda6ec97f1a32d718dba0b17bd24a719')
const save=(file,s)=>writeFileSync(resolve(here,file),s.trimEnd()+'\n')
save('pilot.mjs',src)
const slice=(from,to)=>src.slice(src.indexOf(from),src.indexOf(to))
save('pilot-api.mjs',[
 "import assert from 'node:assert/strict'",
 "import {make,advance,observe,input as U,scale,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'",
 "import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'",
 slice('const {PI,','// A separate new design'),slice('const half=','const uncoded='),slice('function local(','const gt='),
 'export {plan,enroll,local,tick,recover,write,ratio,decode}'
].join('\n'))
// Keep the old selection rule and original test population. Instrument
// the failed writes and print the failed counts instead of stopping.
const old=src.replace(/ if\(lo<1&&hi>1\)return 1\n return lo>=1[^\n]+/,
' return lo<1&&hi>1?1:lo<=0?hi/2:!isFinite(hi)?2*lo:sqrt(hi*lo)')
.replace('if(guardMode){\n  for(const turn', 'if(e>=1e-9)console.log(JSON.stringify({n,mask:cases[n].mask,j,prev,out,e,aspect:aspect(o.T),T:o.T}))\n if(guardMode){\n  for(const turn')
.split('assert.equal(r.n,1024)')[0]
save('old.mjs',old)
async function test(name,args=[],file='pilot.mjs'){
  const res=await promisify(execFile)(process.execPath,['--permission',...[here,resolve(toy,'notebook'),resolve(ngi,'continuous')].map(p=>'--allow-fs-read='+p),file,toy,ngi,...args],{windowsHide:true,cwd:here,maxBuffer:2e6})
  const stdout=res.stdout.replaceAll('\r\n','\n')
  save(name+'.txt',stdout)
  const counts=Object.fromEntries(Array.from(stdout.slice(stdout.lastIndexOf('\n{\n')).matchAll(/^\s+(\w+): ([^,\n]+)/gm),([,k,v])=>[k,+v]))
  const staticRows=stdout.split('\n').filter(l=>l.startsWith('{"type"')).map(l=>JSON.parse(l))
  const failures=stdout.split('\n').filter(l=>l.startsWith('{"n"')).map(l=>JSON.parse(l))
  console.log(name,counts.accepted,counts.success,counts.undo,counts.maxGain,counts.peakAspect,failures.length)
  return {name,counts,staticRows,failures}
}
const out=await Promise.all([test('original'),test('new',['--fresh']),test('guard',['--guard']),test('newGuard',['--fresh','--guard']),test('old',[],'old.mjs')])
save('runs.json',JSON.stringify(out,null,2))
assert.deepEqual(out.map(x=>x.counts.success),[512,512,434,414,499])
assert.deepEqual(out.map(x=>x.counts.cap9),[470,466,470,466,470])
assert.equal(out[4].failures.length,13)
assert.deepEqual(out.slice(0,2).map(x=>x.staticRows[1].harmed),[12,82])
