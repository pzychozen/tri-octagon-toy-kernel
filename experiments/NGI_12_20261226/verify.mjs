import {execFileSync} from 'node:child_process'
import {read,hash} from './common.mjs'
const parts=['clearance/check','diameter/ball','historical/gate_check','windows','forecast','learn','resize','six','build']
for(const m of parts){
 execFileSync(process.execPath,[m+'.mjs'],{cwd:new URL('.',import.meta.url),env:{...process.env,PAIR_VERIFY:'1'},windowsHide:true})
 console.log('Verified',m)
}
console.log('Verified standalone viewer',hash(read('ThirtySeven.html')))
