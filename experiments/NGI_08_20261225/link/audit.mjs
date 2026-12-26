// Geometric timing and spring channel. Installations stay local.
import {send,ack,encode,decode} from './radio.mjs'
import {make,startRows,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
const rows=startRows(65392,8)
const testcases=[
 ['nominal',{}],['fault',{bad:true,erase:2}],['blocked',{blocked:true}],
 ...[-.05,-.02,-.01,.01,.02,.05].map(period=>['raw'+period,{period}]),
 ['gradual+',{drift:.05}],['gradual-',{drift:-.05}],['phase',{shift:1}],['lost',{drop:2}],
 ['noiseSmall',{noise:1e-11}],['noiseLarge',{noise:2e-10}],['noiseRecut',{noise:2e-10,threshold:1e-8}],
 ['noiseHigh',{noise:1e-4,threshold:.0002}],
 ...[-.05,.05].flatMap(period=>[
  ['align'+period,{align:true,period}],
  ['alignBad'+period,{align:true,period,bad:true,erase:2}],
  ['alignWide'+period,{align:true,period,bad:true,erase:2,window:32}],
  ['sync'+period,{sync:true,period,shift:1}],
  ['syncBad'+period,{sync:true,period,shift:1,bad:true,erase:2}],
  ['syncWide'+period,{sync:true,period,shift:1,bad:true,erase:2,window:32}]
 ]),
 ['alignLost',{drop:1,align:true}],['syncLost',{drop:1,sync:true}],['syncShift',{shift:1,sync:true}],
 ['alignShift',{shift:1,align:true}],['syncGradual+',{sync:true,drift:.05,shift:1,bad:true,erase:2,window:32}],
 ['syncGradual-',{sync:true,drift:-.05,shift:1,bad:true,erase:2,window:32}],
 ['alignGradual+',{align:true,drift:.05}],['alignGradual-',{align:true,drift:-.05}],
 ['syncNoise',{sync:true,drift:-.05,shift:1,noise:1e-4,threshold:.0002,window:32}],
 ['syncTangled',{sync:true,period:.05,drift:-.1,shift:1,bad:true,erase:2,noise:1e-4,threshold:.0002,window:32}],
 ['syncReverse',{sync:true,period:-.05,drift:.1,shift:1,bad:true,erase:2,noise:1e-4,threshold:.0002,window:32}],
 ['continuousMinus',{sync:true,window:32,shift:1,period:-.05,bad:true,erase:1,phase:.1}],
 ['continuousPlus',{sync:true,window:32,shift:1,period:.05,bad:true,erase:1,phase:.1}],
 ['continuousDrop',{sync:true,window:32,shift:1,period:.05,bad:true,drop:1,phase:.1}],
 ['syncFaster',{sync:true,period:-.10,shift:1,bad:true,erase:2,window:32}]
]
const opts=(base,w,n)=>({...base,offset:[.23,.57,.23,.57][n],direction:n<2?-1:1,
 shift:base.shift?(w+n)%(base.phase?7:6):0,phase:base.phase?((w+3*n)%19)/19:0,erase:base.erase!==undefined?(w+n)%6:undefined,seed:71+10307*w+n})
const all=[],examples={}
const pair=(n)=>{
 const a=make('fixed',rows[n],.2),b=make('fixed',rows[n+4],.9)
 for(const p of [a,b])advance(p,4096)
 return [a.pair,b.pair]
}
for(const [name,base] of testcases){
 const v={name,ticks:0,correct:0,reject:0,wrong:0,wrongClean:0,detected:0,missedWrong:0,alarmOnCorrect:0}
 for(let n=0;n<4;n++){
   const [a,b]=pair(n)
   for(let w=0;w<625;w++){
     const j=(247*w+n)%625,o=opts(base,w,n)
     const r=send(a,b,j,o)
     const alarm=r.telemetry.centerDrift===null||r.telemetry.centerDrift>1
     v.ticks=r.ticks
     if(r.word===j){v.correct++;v.alarmOnCorrect+=+alarm}
     else if(r.word===null)v.reject++
     else{
       v.wrong++
       v.wrongClean+=+(!r.corrected)
       v.missedWrong+=+(!alarm)
     }
     if(r.word!==j)examples[name+(r.word===null?'Refusal':'Wrong')]??={word:j,n,o,r}
     v.detected+=+alarm
   }
   for(const q of [...a,...b])assert.equal(q.m,0)
 }
 console.log(name,v.correct,v.reject,v.wrong,v.missedWrong)
 assert.equal(v.correct+v.wrong+v.reject,2500)
 all.push(v)
}
assert.equal(all[0].correct,2500)
assert.equal(all[1].correct,2500)
assert.equal(all[2].reject,2500)
assert.equal(all.find(x=>x.name==='raw-0.05').wrong,584)
assert.equal(all.find(x=>x.name==='raw0.05').wrong,390)
assert.equal(decode([8,8,4,4,4,4]),381)
const one={correct:0,wrong:0,rejected:0}
for(let j=0;j<625;j++){
 const v=encode(j).map((d,i)=>[4,8,12,16,21][d]+(i%2?2:-1))
 for(let i=0;i<6;i++)for(let n=0;n<=25;n++){
   const a=v.slice();a[i]=n
   const got=decode(a)
   if(got===j)one.correct++;else if(got===null)one.rejected++;else one.wrong++
 }
}
assert.equal(one.correct,97500)
const acknowledgments=[]
for(const period of [-.05,0,.05])for(const yes of [false,true])for(const bad of [false,true])for(const blocked of [false,true]){
 let correct=0,wrong=0,reject=0
 const [a,b]=pair(3)
 for(let i=0;i<256;i++){
   const r=ack(a,b,yes,{period,offset:i/256,blocked,bad,noise:1e-4,threshold:.0002})
   if(r.word===null)reject++
   else if(r.word===+yes)correct++
   else wrong++
 }
 acknowledgments.push({period,yes,bad,blocked,correct,wrong,reject})
}
writeFileSync('masks.csv',[Object.keys(all[0]),...all.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n')
writeFileSync('traces.json',JSON.stringify({one,examples,acknowledgments},null,2)+'\n')
