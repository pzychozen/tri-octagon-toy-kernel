// Recompute the full participant data independently, byte-compare every
// result with the saved evidence, and clean up only the temporary outputs.
import {mkdtempSync,readFileSync,readdirSync,unlinkSync,rmdirSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join,resolve,dirname,relative} from 'node:path'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const root=mkdtempSync(join(tmpdir(),'NGI06-'))
const env={...process.env,NGI_RESULTS:root}
for(const name of ['run','blind','check']){
  execFileSync(process.execPath,[name+'.mjs'],{env,stdio:'inherit'})
}
const list=p=>readdirSync(p,{recursive:true,withFileTypes:true}).filter(e=>e.isFile()).map(e=>relative(p,join(e.parentPath,e.name))).sort()
const check=list(root)
assert.deepEqual(check,list(resolve('results')))
const hash=createHash('sha256')
for(const k of check){
  const path=resolve(root,k)
  assert([root,join(root,'fresh'),join(root,'original')].includes(dirname(path)))
  const file=readFileSync(path)
  assert(file.equals(readFileSync(join('results',k))),k)
  hash.update(k.replaceAll('\\','/')).update('\0').update(file)
}
console.log(check.length,'files identical',hash.digest('hex'))
for(const k of check)unlinkSync(resolve(root,k))
for(const p of [join(root,'original'),join(root,'fresh'),root])rmdirSync(p)
