import {echo,returnCount} from './natural/echo.mjs'
import {make,advance,startRows} from '../NGI_05_20261225/continuous/receiver.mjs'
import {move,local} from './reader.mjs'
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
// Replay actual three-gate exchanges on all short words. For the larger
// grids, exhaust the integer channel separately from the oscillator test.
function pair(){
 return startRows(808815,2).map(row=>{const m=make('fixed',row,.45);advance(m,4096);return m.pair})
}
const out=[]
function test(L,distinct,live,bound){
 const [a,b]=pair(),R={L,distinct,live,bound,n:0,good:0,veto:0,falseGrant:0,example:null}
 for(let j=1;j<L;j++)for(const sign of [-1,1]){
   move(a[0],sign*j*Math.PI/L-local(a))
   if(distinct&&L===25)assert.equal(returnCount(returnCount(j,sign,L),sign,L),j)
   for(const f of [-1,1])for(const g of [-1,1])
   for(let x=-1;x<=1;x++)for(let y=-bound;y<=bound;y++){
     const c=j+x,s=sign*f
     const enc=(n,h)=>distinct?returnCount(n,h,L):n
     const back=c>0&&c<L?enc(c,s):0
     const grant=!!back&&s*g===sign&&back+y===enc(j,sign)
     if(live){
       const p=echo(a,b,{levels:L,distinct,forwardSlip:x,returnSlip:y,forwardSpin:f,returnSpin:g})
       assert.equal(p.grant,grant)
       assert.equal(p.count,c)
       if(grant)assert.equal(p.sign,s)
     }
     R.n++
     if(!grant)R.veto++
     else if(c===j&&s===sign)R.good++
     else{R.falseGrant++;R.example??={j,sign,f,g,x,y,c,s,back,seen:back+y,expected:enc(j,sign)}}
   }
 }
 assert.equal(R.good,2*(L-1))
 if(distinct&&bound<5)assert.equal(R.falseGrant,0)
 if(bound===5||!distinct)assert(R.falseGrant>0)
 out.push(R)
}
for(const b of [false,true])test(25,b,true,1)
for(const L of [25,75,255])for(const h of [1,4,5])test(L,true,false,h)
console.table(out.map(({example,...r})=>r))
writeFileSync('return-grid.json',JSON.stringify(out,null,2)+'\n')
