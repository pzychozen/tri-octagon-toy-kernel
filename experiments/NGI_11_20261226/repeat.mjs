// Run in NGI_11_20261226 with the sibling studies and checkout available.
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {readFileSync,readdirSync,mkdtempSync,unlinkSync,rmdirSync} from 'node:fs'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const temp=mkdtempSync(join(tmpdir(),'NGI11-'))
const env={...process.env,ELEVEN_OUT:temp,TRANSFER11_VERIFY:'1',GUARD11_VERIFY:'1'}
async function run(name,cwd='.',params=[]){
 const {stdout}=await promisify(execFile)(process.execPath,[name+'.mjs',...params],{env,cwd,windowsHide:true,maxBuffer:4194304})
 console.log('Passed',cwd,name)
 return stdout
}
const normal=s=>s.replaceAll('\r','')
const sha=f=>createHash('sha256').update(readFileSync(f)).digest('hex')
const studies=async()=>{
 await Promise.all([
   (async()=>{await run('run','transfer');await run('shuffle','transfer')})(),
   run('repeat','shape'),run('run','guard'),
   (async()=>{
     const output=await run('pilot11','.', ['../..','../NGI_10_20261225/Doubt.html'])
     assert.equal(normal(output),normal(readFileSync('pilot.txt','utf8')))
     await run('evidence')
   })(),
   (async()=>{for(const task of ['price','links','sparse','phase'])await run(task)})()
 ])
}
const names=['Doubt_corrected.html','source.json','price.json','price_histories.csv','link_examples.json','link_histories.csv','link_summary.csv','sparse.csv','sparse_histories.csv','phase.csv','phase.json']
{
 await studies()
 if(!process.argv.includes('--studies-only')){await run('view');names.push('Inspector.html')}
}
const files=names
assert.deepEqual(readdirSync(temp).sort(),files.sort())
for(const f of files)assert.equal(sha(join(temp,f)),sha(f),f)
for(const f of files)unlinkSync(join(temp,f))
rmdirSync(temp)
console.log('Reproduced',files.length,'root artifacts by SHA-256.')
