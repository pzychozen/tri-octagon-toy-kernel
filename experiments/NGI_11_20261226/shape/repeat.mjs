import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
const run=promisify(execFile)
await Promise.all([['study','0'],['live','0'],['study','1']].map(async([script,sweep])=>{
 await run(process.execPath,[script+'.mjs'],{env:{...process.env,SHAPE_VERIFY:'1',SHAPE_SWEEP:sweep},windowsHide:true})
 console.log('Matched',script,sweep==='1'?'sensitivity':'primary')
}))
