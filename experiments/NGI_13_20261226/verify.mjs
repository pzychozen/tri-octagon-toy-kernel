import assert from 'node:assert/strict'
import {execFile} from 'node:child_process'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {promisify} from 'node:util'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','')
const lab='../../notebook/TriOcta_Lab/web/'
const data=['../NGI_12_20261226/ThirtySeven.html','../NGI_11_20261226/counts/Simplex.html','../NGI_11_20261226/Inspector.html']
const input=read('NGI_13.md')
assert.equal(input.split('// BEGIN PILOT13')[1].split('// END PILOT13')[0],read('pilot13.mjs'))
for(const file of [...data,lab+'portal-math.js',lab+'portal-gate-math.js']){
 const hash=createHash('sha256').update(readFileSync(new URL(file,import.meta.url))).digest('hex')
 assert(input.includes(hash+'  '+file.split('/').at(-1)),'Changed input '+file)
}
async function run(name,...args){
 const {stdout}=await promisify(execFile)(process.execPath,[name+'.mjs',...args],{cwd:new URL('.',import.meta.url),windowsHide:true,maxBuffer:10e6,env:{...process.env,NGI13_VERIFY:'1',GUARD13_WRITE:'0',ORIENT13_SAVE:'0'}})
 if(name==='pilot13')assert.equal(stdout.replaceAll('\r',''),read('pilot.txt'))
 console.log('Verified',name)
}
await run('teachers')
await Promise.all([
 (async()=>{await run('pilot13','../..',...data);await run('relay')})(),
 (async()=>{await run('orientation/experiment');await run('orientation/fresh')})(),
 (async()=>{await run('study');await run('stream/holdout')})(),
 (async()=>{await run('guard/run');await run('stream/run')})()
])
if(!process.argv.includes('--data'))await run('build')
console.log('Reproduction complete')
