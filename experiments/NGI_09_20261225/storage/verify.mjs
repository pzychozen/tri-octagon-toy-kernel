import {execFileSync} from 'node:child_process'
import {mkdtempSync,readFileSync,unlinkSync,rmdirSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const root=mkdtempSync(join(tmpdir(),'NGI09-storage-'))
for(const name of ['coexist.mjs','counter.mjs'])execFileSync(process.execPath,[name],{
  env:{...process.env,NGI_STORAGE_OUT:root},windowsHide:true
})
for(const file of ['events.csv','summary.csv','counter.json']){
 const output=join(root,file),b=readFileSync(output)
 assert(b.equals(readFileSync(file)),file)
 console.log(file,b.length,createHash('sha256').update(b).digest('hex'))
 unlinkSync(output)
}
rmdirSync(root)
