// Re-run with a fresh output directory and compare the 11 matched worlds.
// SHA uses portable forward file names. Large files are streamed.
import {createReadStream,mkdtempSync,readdirSync,rmdirSync,unlinkSync,readFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {tmpdir} from 'node:os'
import {join,basename} from 'node:path'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const dir=mkdtempSync(join(tmpdir(),'NGI09-paired-'))
const env={...process.env,NINE_OUT:dir,NINE_DEV:'no'}
for(const f of ['run','statistics'])execFileSync(process.execPath,[f+'.mjs'],{env,windowsHide:true,stdio:'ignore'})
const audit=createHash('sha256')
async function hash(name){
 const h=createHash('sha256')
 for await(const c of createReadStream(name))h.update(c)
 return h.digest('hex')
}
const files=readdirSync(dir).sort()
assert.equal(files.length,25)
for(const f of files){
 assert.equal(basename(f),f)
 const actual=await hash(join(dir,f))
 assert.equal(actual,await hash(join('evidence',f)),f)
 audit.update(f+' '+actual+'\n')
}
const pilot=execFileSync(process.execPath,['pilot09.mjs','../..','../NGI_08_20261225/Return_trip.html'],{windowsHide:true})
assert.equal(pilot.toString().replaceAll('\r',''),readFileSync('pilot.txt','utf8').replaceAll('\r',''))
console.log('Pilot replay matches. Independent refresh of',files.length,'files matched.',audit.digest('hex'))
for(const name of files)unlinkSync(join(dir,name))
rmdirSync(dir)
