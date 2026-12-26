import {readFileSync,writeFileSync} from 'node:fs'
import {make,advance,startRows} from '../NGI_05_20261225/continuous/receiver.mjs'
import {spin,three} from './spin.mjs'
import {local,move} from './reader.mjs'
import {echo} from './natural/echo.mjs'
import {send,ack} from './link/radio.mjs'
import assert from 'node:assert/strict'
const pair=()=>startRows(809708,2).map(row=>{
 const s=make('fixed',row,.7);advance(s,4096);return s.pair
})
const fixed={},turns={}
for(const sign of [-1,1])for(let j=2;j<=23;j++){
 const [a,b]=pair()
 move(a[0],sign*j*Math.PI/25-local(a))
 const single=spin(a,b)
 const seq=three(a,b,{ratio:1.05,delay:5})
 assert(single.k!==null&&seq.k!==null)
 turns[sign*j]={contact:single.count,counts:seq.lengths,T:seq.period,k:seq.k*180/Math.PI,sign:seq.sign}
 fixed[sign*j]=[false,true].flatMap(distinct=>[{}, {forwardSlip:1},{forwardSlip:1,returnSlip:-1},{blockReverse:true}].map((opt,n)=>{
   const log=echo(a,b,{...opt,distinct})
   assert.equal(log.grant,n===0||(!distinct&&n===2))
   assert.equal(log.count,j+(opt.forwardSlip||0))
   if(log.grant)assert.equal(log.sign,sign)
   return {heard:log.count,back:log.received??(opt.blockReverse?0:log.count+(opt.returnSlip||0)),pulse:log.sentBack??log.count,want:log.expected??j,grant:log.grant}
 }))
}
const radio=[]
for(const [shift,transform,sync] of [[0,false,false],[3,false,false],[3,true,false],[3,false,true]]){
 const [a,b]=pair()
 const cfg=sync?{shift,sync,window:32}:{shift}
 const f=x=>transform?(106*x+318)%625:x
 const heard=send(a,b,66,cfg)
 const back=send(b,a,f(heard.word),cfg)
 const g=ack(a,b,back.word===f(66))
 radio.push({forward:heard.counts,returned:back.counts,heard:heard.word,back:back.word,needed:f(66),grant:g.word,ticks:heard.ticks+back.ticks+g.ticks})
}
assert.deepEqual(radio.map(x=>x.grant),[1,1,0,1])
assert.deepEqual(radio.map(x=>x.heard),[66,195,195,66])
const template=readFileSync('instrument.html','utf8')
const html=template.replace('/*READINGS*/null',JSON.stringify({fixed,radio,turns}))
new Function(html.split('<script>')[1].split('</script>')[0])
writeFileSync('Return_trip.html',html)
console.log('Built the interactive view from 352 analog , 88 variable-speed and 4 six-window trials.',radio)
