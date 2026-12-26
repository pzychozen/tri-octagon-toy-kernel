// Run from this directory with Node 24.24.0. Reviewed reference and
// computational checks run as child processes with read-only file access.
import {readFileSync, writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const text = name => readFileSync(resolve(import.meta.dirname,name),'utf8').replaceAll('\r\n','\n').trimEnd()
const sha = s => createHash('sha256').update(s).digest('hex')
const pins = JSON.parse(text('sources.json'))
for (const [name,key] of Object.entries(pins)) assert.equal(sha(text(name)),key,name)
const block = text('../NGI_06.md').split('// BEGIN NGI06\n')[1].split('// END NGI06')[0].trimEnd()
assert.equal(block,text('reference.mjs'),'reference source differs from reviewed code block')
const src = block.split('\n')
const api = [...src.slice(0,81).filter((_,i)=>![3,11].includes(i)),src[93],
             ...src.slice(215,259),'export {proposal,replayProposal}'].join('\n')
assert.equal(api,text('reference-api.mjs'),'reference excerpt differs from approved functions')
const here = import.meta.dirname
const toy = resolve(here,'../../..')
const ngi = resolve(here,'../../NGI_05_20261225')
function run(script, inputs=[]) {
  const before = performance.now()
  const res = spawnSync(process.execPath,[
    '--permission',...([here,resolve(ngi,'continuous'),resolve(toy,'notebook')].map(d=>'--allow-fs-read='+d)),
    script,toy,ngi,...inputs
  ],{cwd:here,encoding:'utf8',windowsHide:true,maxBuffer:16*1024*1024})
  if(res.error) throw res.error
  if(res.status!==0) throw Error(res.stderr || 'child failed')
  if(res.stderr) console.warn(res.stderr)
  const raw = res.stdout.replaceAll('\r\n','\n').trimEnd()+'\n'
  console.log(script,'seconds',((performance.now()-before)/1000).toFixed(3),'SHA256',sha(raw))
  return raw
}
const ref=run('reference.mjs')
const rows=ref.trim().split('\n').map(s=>JSON.parse(s))
assert.equal(rows.length,12)
assert.equal(rows[5].both,8192)
assert.equal(rows[6].signs,8117)
assert.equal(rows[9].hold,512)
assert.equal(rows[10].four.allSigns,336)
assert.equal(rows[11].replay.both,512)
writeFileSync(resolve(here,'reference.jsonl'),ref)
if(!process.argv.includes('--reference-only')){
  const audit=JSON.parse(run('audit.mjs'))
  const [search,noise,closed,paced,warm,hot,matched] = audit.streams
  assert.equal(search.rawFailuresByEdit[0],128)
  assert(search.rawFailuresByEdit.slice(1).every(n=>n===0))
  for (const s of [search,closed,paced,warm,hot]) {
    assert.equal(s.write.predictedSix,8192)
    assert.equal(s.write.bothRaw,8192)
    assert.deepEqual(s.write.protect.changed,[0,8192,8192])
    assert.equal(s.perfect,128)
  }
  for (const s of [warm,hot]) assert.equal(s.start.bothRaw,8192)
  assert.equal(noise.start.signPairs,matched.start.signPairs)
  assert.equal(noise.signStreams,matched.signStreams)
  assert(audit.first.near_limit.pairGainError<1e-9 && !audit.first.near_limit.correctPairSigns)
  assert.equal(audit.first.four_avoidable.code,7)
  assert.equal(audit.gaps.length,270)
  for(const [key,data] of Object.entries(audit)){
    assert.match(key,/^[a-z_]+$/)
    const name = key+'.json'
    writeFileSync(resolve(here,name),JSON.stringify(data,null,2)+'\n')
    console.log('saved',name)
  }
}
