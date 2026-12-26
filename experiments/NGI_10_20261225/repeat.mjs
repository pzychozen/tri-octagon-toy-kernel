// Verify the existing evidence without overwriting it. Node 24.24.0.
import {readFileSync,mkdtempSync,readdirSync,unlinkSync,rmdirSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {createHash} from 'node:crypto'
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
import assert from 'node:assert/strict'
const out=mkdtempSync(join(tmpdir(),'NGI10-'))
const env={...process.env,TEN_OUT:out,NGI10_MATCH:'1',TRIAL_VERIFY:'1',TEN_AUDIT_VERIFY:'1'}
const hash=f=>createHash('sha256').update(readFileSync(f)).digest('hex').toUpperCase()
for(const line of readFileSync('design.sha256','utf8').trim().split(/\r?\n/)){
 const [digest,file]=line.split(/ +/);assert.equal(hash(file),digest,file)
}
const handoff=readFileSync('NGI_10.md','utf8').replaceAll('\r','')
assert(handoff.includes(readFileSync('pilot10.mjs','utf8').replaceAll('\r','').trim()))
for(const [path,digest] of Object.entries({'README.md':'9ec7ed7eb2fcae3c0590a8ebb8cef959c05bd9cd7d228d301224fe8b7b62b3ed','Six_openings.html':'21b79c0fe0f92d5a6593a5b56344dc13f2adc95b1e8443aa8f08fc8345b0563f'}))assert.equal(hash('../NGI_09_20261225/'+path),digest.toUpperCase())
async function launch(name,cwd='.',more=[]){
 const {stdout}=await promisify(execFile)(process.execPath,[name+'.mjs',...more],{cwd,env,windowsHide:true,maxBuffer:1024*1024*4})
 console.log('Verified run',cwd,name)
 return stdout
}
await launch('train')
assert.equal(hash('training.json'),hash(join(out,'training.json')))
await Promise.all([
 (async()=>{for(const n of ['study','online','checks','view'])await launch(n)})(),
 (async()=>{await launch('study','angle');await launch('limits','angle');await launch('sectors')})(),
 (async()=>{await launch('run','trial');await launch('audit','audit')
   const text=await launch('pilot10','.', ['../..','../NGI_09_20261225/Six_openings.html'])
   assert.equal(text.replaceAll('\r',''),readFileSync('pilot.txt','utf8').replaceAll('\r',''))
 })()
])
const names=['training.json','results.csv','paired.csv','histories.csv.gz','coverage.json','failures.json','streams.csv','online.csv','checks.csv','checks_detail.csv','Doubt.html','sectors.json']
assert.deepEqual(readdirSync(out).sort(),names.sort())
for(const name of names)assert.equal(hash(join(out,name)),hash(name),name)
console.log('Matched',names.length,'root outputs by SHA-256, supplied pilot text, three substudies and all eight design hashes.')
for(const file of names)unlinkSync(join(out,file))
rmdirSync(out)
