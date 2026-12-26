import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','').trimEnd()
function table(f){
 const [head,...rows]=read(f).split('\n'),fields=head.split(',')
 return rows.map(line=>Object.fromEntries(line.split(',').map((v,i)=>[fields[i],isNaN(+v)?v:+v])))
}
const cases=JSON.parse(read('pilot/witness.json')).cases.map(({frames,...s})=>s)
const scores=table('judgment/summary.csv').filter(r=>r.reply===2)
const hidden=table('closed.csv').filter(r=>r.method!=='train')
assert.equal(hidden.length,24)
const stress=table('conditions.csv')
assert.deepEqual(cases.map(s=>s.once.effects-s.stop.effects),[70,71,5,-49])
assert.equal(stress.length,156)
assert.equal(scores.find(r=>r.method==='doubt').knocks,8609)
const source=read('viewer.html').replace('/*DATA*/null',JSON.stringify({cases,scores,stress,hidden}))
if(process.argv.includes('--write'))writeFileSync(new URL('Doubt.html',import.meta.url),source+'\n')
else assert.equal(source===read('Doubt.html'),true)
console.log('Verified',cases.length,'traces,',scores.length,'policies and controls,',stress.length,'stress conditions.')
