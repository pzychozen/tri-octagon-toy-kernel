import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').trim().replaceAll('\r','')
function csv(f){
 const [header,...lines]=read(f).split('\n').map(x=>x.split(','))
 return lines.map(row=>Object.fromEntries(header.map((k,i)=>[k,isNaN(+row[i])?row[i]:+row[i]])))
}
const policy={}
for(const n of [0,10]){
 const rows=csv('decision/summary.csv').filter(x=>x.group==='split'&&x.wait===2&&x.loss===(n||'clean'))
 policy[n]=[rows[0].contacts,Math.max(...rows.filter(x=>x.policy.startsWith('fixed')).map(x=>x.ok)),...['phase','fitted','every'].map(k=>rows.find(x=>x.policy===k).ok)]
}
const names={fixed:'Unchanged',lowerRepeat:'Listen, then hold',lowerBlind:'Keep alternating',bothOnce:'Both shift once',bothBlind:'Both alternate every 24 ticks'}
const rescue=csv('routes.csv').map(x=>({...x,label:x.mode==='bothBlind'?'Both alternate every '+x.w+' ticks':names[x.mode]}))
const cases=JSON.parse(read('cases.json'))
assert.equal(cases.length,248)
const html=read('viewer.html').replace('__CASES__',JSON.stringify(cases)).replace('__TESTS__',JSON.stringify(csv('cross.csv'))).replace('__POLICY__',JSON.stringify(policy)).replace('__RESCUE__',JSON.stringify(rescue))
if(process.argv.includes('--write'))writeFileSync(new URL('After_silence.html',import.meta.url),html+'\n')
else assert(read('After_silence.html')===html)
console.log('Checked',cases.length,'replays and',rescue.length,'gate policies across two registrations')
