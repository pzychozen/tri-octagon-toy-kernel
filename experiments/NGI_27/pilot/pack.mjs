import {pathToFileURL} from 'node:url'
import {resolve} from 'node:path'
import {writeFileSync} from 'node:fs'
const {pair}=await import(pathToFileURL(resolve(process.argv[2],'experiments/NGI_24_Influence/pilot/listen.mjs')))
const rows=[]
for(const s of [275204,...[427100,447100].flatMap(base=>Array.from({length:256},(_,i)=>base+i))]){
 const [l,u]=pair(s,process.argv[3])
 rows.push(Buffer.from(Array.from(l.pin,(v,i)=>v+1+4*l.reach[i]+32*(u.pin[i]+1))))
}
writeFileSync('prepared.bin',Buffer.concat(rows))
