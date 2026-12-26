import {spawn} from 'node:child_process'
import {once} from 'node:events'
import {createHash} from 'node:crypto'
import {readFileSync,writeFileSync,existsSync,mkdirSync} from 'node:fs'
import {worlds} from './world.mjs'
const files=['learner.mjs','participant.mjs','world.mjs','trial.mjs','plan.md','guard/tape.json']
const digest=Object.fromEntries(files.map(f=>[f,createHash('sha256').update(readFileSync(f)).digest('hex')]))
if(!existsSync('frozen.json'))writeFileSync('frozen.json',JSON.stringify(digest,null,2)+'\n')
if(JSON.stringify(digest)!==JSON.stringify(JSON.parse(readFileSync('frozen.json'))))throw Error('experiment specification changed')
const dir=process.env.NINE_OUT||'evidence'
const dev=process.env.NINE_DEV==='yes'
const jobs=dev?['surprise','relay']:[...worlds,'relay']
await Promise.all(Array.from({length:4},async()=>{
 while(jobs.length){
  const p=spawn(process.execPath,['trial.mjs','../..',dev?'development':'fresh',jobs.shift(),dev?'development':dir],{stdio:'inherit',windowsHide:true})
  if((await once(p,'exit'))[0]!==0)throw Error('trial aborted')
 }
}))
