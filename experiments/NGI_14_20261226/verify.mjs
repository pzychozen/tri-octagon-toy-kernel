// Run with node verify.mjs for the compact audit or add --all for full numerical replay.
import {readFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
const raw=f=>readFileSync(new URL(f,import.meta.url)),norm=x=>String(x).replaceAll('\r','').trim()
const read=f=>norm(f.endsWith('.gz')?gunzipSync(raw(f)):raw(f))
const parse=f=>{
 const [header,...lines]=read(f).split('\n'),cols=header.split(',')
 return lines.map(l=>Object.fromEntries(l.split(',').map((x,i)=>[cols[i],x])))
}
const sum=(r,k)=>r.reduce((s,x)=>s+Number(x[k]),0)
const env={...process.env,VERIFY14:'1',NGI14_VERIFY:'1',GUARD14_WRITE:'0',TRAFFIC14_WRITE:'0',NO_COLOR:'1'}
function run(file,args=[],expect=null){
 const out=spawnSync(process.execPath,[file,...args],{cwd:fileURLToPath(new URL('.',import.meta.url)),encoding:'utf8',env,maxBuffer:16*1024*1024})
 if(out.status!==0)throw Error(file+' '+out.stderr)
 if(expect)assert.equal(norm(out.stdout),read(expect))
 console.log('Verified',file,...args)
}
const archive='../NGI_13_20261226/Relay.html'
assert.equal(createHash('sha256').update(raw(archive)).digest('hex'),'81589436da20a623c42c2dded6e787c57bab8080e4f1cc5a0564121b590cb3a9')
assert.equal(norm(read('NGI_14.md').split('// BEGIN PILOT14')[1].split('// END PILOT14')[0]),read('pilot14.mjs'))
const r=parse('transitions.csv')
assert.equal(r.length,7776)
for(const mode of ['mixed','phases','counters','checked']){
 const v=r.filter(x=>x.mode===mode)
 for(let j=0;j<24;j++)assert.equal(new Set(v.filter(x=>+x.u===j).map(x=>x.fromA+x.fromB+x.a+x.b)).size,81)
 assert(v.every(x=>x.readA===x.a&&x.readB===x.b&&+x.err<1e-10&&+x.state<1e-10))
}
for(const key of ['signs','safe5','width','undoIdentity'])assert.equal(sum(parse('guard/summary.csv'),key),14976)
assert.equal(parse('guard/audit.csv.gz').length,14976)
const a=parse('relay/dual.csv')
assert.equal(sum(a.filter(x=>x.kind==='bridge'),'pairOK'),1152)
assert.equal(sum(a.filter(x=>x.kind==='chart'),'pairOK'),409)
assert.equal(sum(a.filter(x=>x.kind==='bridge'),'innerOnly'),0)
assert.equal(sum(parse('guard/summary.csv'),'n'),14976)
const t=parse('traffic/summary.csv')
assert.equal(sum(t,'checks'),345600);assert.equal(parse('traffic/histories.csv.gz').length,11520)
const p=parse('projection.csv')
assert.equal(p.length,1440);assert.equal(sum(p,'perfect'),0)
const z=parse('contexts.csv')
const pages=read('README.md')
for(const n of [138452,135241,131971,134174,69259])assert(pages.includes(n.toLocaleString('en-US')))
assert.deepEqual(parse('scores.csv').slice(0,8).map(x=>+x.correct),[138452,138452,138452,138452,138452,135241,131971,134174])
for(const s of parse('scores.csv')){
 const trials=z.filter(x=>x.name===s.name&&((x.a===x.b)===(s.group==='same')))
 assert.equal(sum(trials,'right'),+s.correct);assert.equal(sum(trials,'mismatches'),+s.disagreements)
 assert.equal(trials.length*1200,+s.trials)
}
console.log('Data and cross-checks OK')
run('build.mjs')
if(process.argv.includes('--all')||process.argv.includes('--pilot'))run('pilot14.mjs',['../..',archive],'pilot.txt')
if(process.argv.includes('--all')){
 run('independence.mjs',[],'independence.txt')
 run('projection.mjs');run('contexts.mjs');run('contexts.mjs',['--random-origin'])
 for(const task of ['relay/experiment','relay/dual','relay/precision','guard/run','guard/legacy','traffic/run'])run(task+'.mjs')
}
