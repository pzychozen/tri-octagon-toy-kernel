// Compact dial data for the viewer. Keep the local inputs separate from the grader.
import {readFileSync,writeFileSync} from 'node:fs'
import {read,simulate} from '../NGI_18_Encounter/observer.mjs'
import assert from 'node:assert/strict'
const {frames}=simulate(read(process.argv[2],24).series,{origin:30})
const side=s=>s>0?'U':'L'
const pin=(s,j)=>side(s)+'ABC'[j]
const sensor=[],grade=[]
let old=[1,1]
for(const f of frames){
 const signs=[f.lower,f.upper],i=+(f.Z.side===1)
 sensor.push(f.inReach?[side(f.Z.side),f.Z.angle,old[i],signs[i]]:null)
 old=signs
 const a=f.out,b=f.due
 grade.push([a?pin(a.side,a.j):'',b?pin(-b.side,b.dest):'',f.verdict||'',b?pin(b.side,b.j):''])
}
assert.equal(sensor.filter(Boolean).length,1576)
const ledger=new URL('seed24.json',import.meta.url)
const out=JSON.stringify({sensor,grade})+'\n'
if(process.argv.includes('--write'))writeFileSync(ledger,out)
else assert.equal(out,readFileSync(ledger,'utf8').replaceAll('\r',''))
console.log(sensor[2204],grade[2204],sensor[2258],grade[2258])
