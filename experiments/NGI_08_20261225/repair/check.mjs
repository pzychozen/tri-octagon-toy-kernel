import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import assert from 'node:assert/strict'
const files=['api.mjs','pilot.mjs','replay.txt','grid.csv','grid.json','first.json','sensitivity.json','collide.json','width.json','safe.json','live.json']
const hash=p=>createHash('sha256').update(readFileSync(p)).digest('hex')
const before=files.map(hash)
for(const test of ['reproduce','grid','sensitivity','collide','width','safe','live']){
 execFileSync(process.execPath,[test+'.mjs'],{windowsHide:true})
 console.log(test,'passed')
}
assert.deepEqual(files.map(hash),before)
console.log(files.length,'byte-identical outputs')
