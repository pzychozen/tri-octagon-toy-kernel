// Deterministic reproduction check of this directory's numeric artifacts.
import {readFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const hash=createHash('sha256')
const files=['labels.json','separation.json','demo.json','study.csv','study.json']
const previous=files.map(f=>readFileSync(f))
for(const s of ['labels','separation','demo','study'])execFileSync(process.execPath,[s+'.mjs'],{windowsHide:true})
for(const [i,path] of files.entries()){
 const bytes=readFileSync(path)
 assert(bytes.equals(previous[i]),path)
 hash.update(path).update('\0').update(bytes)
}
console.log('Five files identical',hash.digest('hex'))
