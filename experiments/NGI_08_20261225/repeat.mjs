// Regenerate all sealed evidence in an isolated output directory.
import {execFileSync} from 'node:child_process'
import {mkdtempSync,readdirSync,readFileSync,unlinkSync,rmdirSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join,resolve,dirname,relative} from 'node:path'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const root=mkdtempSync(join(tmpdir(),'NGI08-'))
const env={...process.env,NGI_OUT:root}
delete env.NGI_RUN
execFileSync(process.execPath,['run.mjs'],{env,stdio:'inherit'})
const list=p=>readdirSync(p,{recursive:true,withFileTypes:true}).filter(e=>e.isFile()).map(e=>relative(p,join(e.parentPath,e.name))).sort()
const files=list(root)
assert.deepEqual(files,list(resolve('evidence')))
const hash=createHash('sha256')
for(const k of files){
  const path=resolve(root,k)
  assert([root,join(root,'fresh'),join(root,'original')].includes(dirname(path)))
  const file=readFileSync(path)
  assert(file.equals(readFileSync(join('evidence',k))),k)
  hash.update(k.replaceAll('\\','/')).update('\0').update(file)
}
console.log(files.length,'sealed files identical',hash.digest('hex'))
for(const k of files)unlinkSync(resolve(root,k))
for(const p of [join(root,'original'),join(root,'fresh'),root])rmdirSync(p)
