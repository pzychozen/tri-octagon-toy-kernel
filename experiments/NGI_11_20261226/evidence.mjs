// Source checks. Generate a separate corrected edition, preserving the prior one.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const old='../NGI_10_20261225/',out=process.env.ELEVEN_OUT||'.'
const get=f=>readFileSync(old+f,'utf8'),sha=b=>createHash('sha256').update(b).digest('hex')
const paper=readFileSync('NGI_11.md','utf8').replaceAll('\r','')
const src=readFileSync('pilot11.mjs','utf8').replaceAll('\r','')
assert(paper.includes(src.trim()))
const hashes={}
for(const f of ['README.md','methods.md','Doubt.html']){
 const digest=sha(readFileSync(old+f));assert(paper.includes(digest));hashes[f]=digest
}
const page=get('Doubt.html'),data=JSON.parse(page.match(/^const data=(\{.*\}), \$=id/m)[1])
const [header,...pairs]=get('trial/paired.csv').trim().split(/\r?\n/)
const rows=pairs.map(line=>Object.fromEntries(header.split(',').map((k,i)=>{
 const v=line.split(',')[i];return [k,isNaN(+v)?v:+v]
})))
assert.deepEqual(rows,data.live)
assert.match(get('trial/run.mjs'),/const arrives=r=>\+\(tie\?!outage&&coin<\.1:road===r\)/)
const visit=rows.filter(r=>r.t===27&&r.world!=='outage')
assert.equal(visit.length,2)
for(const r of visit)assert(r.tie===1&&r.y===1&&r.word===622&&r.b===-1)
const before='Same check. Same success. Different meaning.'
const caption='With a lasting reversal only the chosen road worked. After restoration either road worked.'
assert(page.includes(before)&&page.includes(caption))
const revised=page.replace(before,'Same check. Same success. Both roads worked.').replace(caption,
  'At visit 27 either road would have worked in both worlds. Only the grader sees this tie.')
  .replace('NGI 10</strong>','NGI 10 · ERRATUM</strong>')
  .replace('Local observational replay','Corrected visit 27 · <a href="README.md">NGI 11 notes</a>')
  .replaceAll('href="trial/','href="'+old+'trial/').replace('href="results.csv"','href="'+old+'results.csv"')
  .replace('href="README.md">Research notes','href="'+old+'README.md">Original report')
assert.deepEqual(JSON.parse(revised.match(/^const data=(\{.*\}), \$=id/m)[1]),data)
writeFileSync(out+'/Doubt_corrected.html',revised)
const tmp=mkdtempSync(join(tmpdir(),'zero11-')),file=join(tmp,'zero.mjs')
const fault=src.replace('const zeroTolerance=1e-12','const zeroTolerance=0').replace(/\nsummarize\(.*$/gm,'')
writeFileSync(file,fault)
let trace
try{execFileSync(process.execPath,[file,'../..',old+'Doubt.html'],{stdio:'pipe',windowsHide:true})}
catch(e){trace=e.stderr.toString().match(/inspection, history \d+, event \d+/)?.[0]}
assert.equal(trace,'inspection, history 3, event 133')
unlinkSync(file);rmdirSync(tmp)
const audit={hashes,events:rows.length,visits:visit,quantizationFailure:trace}
writeFileSync(out+'/source.json',JSON.stringify(audit,null,2)+'\n')
console.log('Supplied hashes verified. Visit 27 two ties. With zero tolerance:',trace)
