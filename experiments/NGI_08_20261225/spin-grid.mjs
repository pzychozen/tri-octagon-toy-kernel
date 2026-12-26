import {spin,three} from './spin.mjs'
import {local,move,wrap} from './reader.mjs'
import {make,advance,startRows} from '../NGI_05_20261225/continuous/receiver.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const out=[],pi=Math.PI
const sample=[]
for(const [name,options] of Object.entries({uniform:{depth:0},aligned:{},slow:{ratio:1.05},fast:{ratio:.95},late:{delay:1},fine:{ticks:510},blocked:{blocked:true},three:{three:true},slower:{three:true,ratio:1.05,delay:5},faster:{three:true,ratio:.95,delay:5},unmarked:{three:true,shift:1},drift:{three:true,drift:.05},off:{three:true,blocked:true}})){
 const [a,b]=startRows(844127,2).map(row=>{const s=make('fixed',row,.4);advance(s,4096);return s.pair})
 const result={name,n:0,correct:0,wrong:0,refused:0,low:Infinity,high:0,maxAcceptedError:0}
 for(const sign of [-1,1])for(let j=1;j<=179;j++){
   const w=sign*j*pi/180
   move(a[0],w-local(a))
   for(const x of a)move(x,1.334)
   const y=options.three?three(a,b,options):spin(a,b,options)
   if(options.three)y.count=y.lengths.reduce((x,z)=>x+z,0)
   assert(abs(wrap(local(a)-w))<1e-9)
   result.n++;result.low=Math.min(result.low,y.count);result.high=Math.max(result.high,y.count)
   if(y.k===null)result.refused++
   else{
     const e=abs(wrap(y.k*2*y.sign-w))/2
     result.maxAcceptedError=Math.max(result.maxAcceptedError,e*180/pi)
     if(e<=y.error+1e-9&&y.sign===sign)result.correct++
     else result.wrong++
   }
   if(name==='aligned'&&sign===1&&[15,30,45,60,75,90,105,120,135,150,165].includes(j))
      sample.push({gap:j,actual:y.count,ideal:150*(.5-.75*Math.cos(w)/pi),halfWidth:y.k*180/pi})
 }
 if(name==='uniform')assert.equal(result.low,result.high)
 if(name==='aligned'||['fine','three','slower','faster'].includes(name))assert.equal(result.wrong,0)
 if(name==='blocked')assert.equal(result.refused,358)
 out.push(result)
}
function abs(x){return Math.abs(x)}
console.table(out);console.table(sample)
writeFileSync('spin-grid.json',JSON.stringify({out,sample},null,2)+'\n')
