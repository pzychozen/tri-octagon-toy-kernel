import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {createHash} from 'node:crypto'
import {execFileSync} from 'node:child_process'
const here=import.meta.dirname
const toy=resolve(here,'../../..')
const ngi=resolve(here,'../../NGI_05_20261225')
const read=p=>readFileSync(resolve(here,p),'utf8').replaceAll('\r\n','\n').trimEnd()
const sha=s=>createHash('sha256').update(s).digest('hex')
const pins=JSON.parse(read('../../NGI_06_20261225/replay/sources.json'))
for(const [key,pin] of Object.entries(pins))if(key.startsWith('../../'))assert.equal(sha(read(key)),pin,key)
const src=read('../NGI_08.md').split('// BEGIN PILOT08\n')[1].split('// END PILOT08')[0].trimEnd()
assert.equal(sha(src),'bf63036533174d42ef2345cd72f7da8b692355d66d30236e602bc68a95ef9cb2')
const save=(file,s)=>writeFileSync(resolve(here,file),s.trimEnd()+'\n')
save('pilot.mjs',src)
const slice=(from,to)=>src.slice(src.indexOf(from),src.indexOf(to))
save('api.mjs',[
 "import assert from 'node:assert/strict'",
 "import {make,startRows,rngFor,advance,observe,input as U,scale,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'",
 "import {portalPhysics as F} from '../../../notebook/TriOcta_Lab/web/portal-math.js'",
 slice('const {PI,','function contactCheck'),slice('function fresh(','function send('),
 'export {fresh,plan,enroll,local,tick,decoded,ratio,estimate,rel,unpack,payload,point}'
].join('\n'))
const stdout=execFileSync(process.execPath,['--permission',...[here,resolve(toy,'notebook'),resolve(ngi,'continuous')].map(p=>'--allow-fs-read='+p),'pilot.mjs',toy,ngi],{cwd:here,windowsHide:true,maxBuffer:2e6}).toString().replaceAll('\r\n','\n')
save('replay.txt',stdout)
const runs=stdout.split('\n{\n  seed: ').slice(1).map(s=>Object.fromEntries(Array.from(('  seed: '+s).matchAll(/^\s+(\w+): ([^,\n]+)/gm),([,k,v])=>[k,+v])))
assert.deepEqual(runs.map(r=>r.ok),[438,416])
for(const r of runs)assert.equal(r.undo,r.ok)
console.log(stdout)
