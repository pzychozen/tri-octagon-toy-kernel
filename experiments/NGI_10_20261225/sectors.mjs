// Distil the randomized table to angular intervals ONCE. Only the
// interval endpoints cross into the live invitation function.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {value} from './decide.mjs'
import {encode} from './angle/clock.mjs'
import {run} from './angle/episode.mjs'
const root=process.env.TEN_OUT||'.'
const table=JSON.parse(readFileSync(root+'/training.json')).high.cells
const cuts=[0,.2+1e-12,.32+1e-12,.60+1e-12,.80+1e-12,1]
function compile(table,price){
 const spans=[]
 for(let n=0;n<4;n++){
   let i=0
   while(i<5){
     const left=i
     while(i<5&&value(table[5*Math.min(n,2)+i])>price)i++
     if(left===i){i++;continue}
     if(left!==0)throw Error('this compact decoder requires contiguous central bins')
     // In this table every selected set is a central band in its quadrant.
     // Its zero end is internal. Only the upper magnitude edge is tested.
     const endpoints=[encode(cuts[i],n),encode(-cuts[i],n)].sort((a,b)=>a-b)
     spans.push(endpoints)
   }
 }
 return spans
}
function detector(spans){
 const tau=2*Math.PI
 return function buy(theta){
   const turn=(theta%tau+tau)%tau
   return spans.some(([lo,hi])=>lo<=turn&&turn<=hi)
 }
}
const spans=compile(table,.10),sectors=detector(spans)
const logs=gunzipSync(readFileSync('angle/events.csv.gz')).toString().trimEnd().split('\n').slice(1)
const report={price:.1,degrees:spans.map(s=>s.map(v=>v*180/Math.PI)),worlds:{},calibration:[]}
for(const world of ['long','brief','same']){
 const name='learned-'+world
 const expected=logs.filter(v=>v.startsWith(name+','))
 const rows=[],totals={visits:0,asks:0,errors:0,undoComplete:0,routeDiff:0,askDiff:0}
 for(let h=0;h<32;h++){
   const {data,m}=run({world,name,clean:true,learned:true,sectors},h)
   rows.push(...data)
   for(const k in totals)totals[k]+=m[k]
 }
 assert.equal(expected.length,8192)
 assert.deepEqual(rows,expected)
 report.worlds[world]={...totals,digest:createHash('sha256').update(rows.join('\n')).digest('hex')}
}
for(const bits of [7,8,10,12,16]){
 const s=2*Math.PI/(2**bits)
 const quant=detector(spans.map(pair=>pair.map(t=>s*Math.round(t/s))))
 let diff=0,total=0
 for(let n=0;n<4;n++){
   const reach=n===0?1:2*(7/8)**n-1
   for(let i=-10000;i<=10000;i++){
     const x=i/10000
     if(Math.abs(x)>reach||n&&Math.abs(x)<=.05)continue
     const t=encode(x,n)
     diff+=+(quant(t)!==sectors(t));total++
   }
 }
 report.calibration.push({bits,diff,total})
}
writeFileSync(root+'/sectors.json',JSON.stringify(report,null,2)+'\n')
console.log(report)
