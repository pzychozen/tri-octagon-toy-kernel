// Whole seed pairs resampled. The fitted model and startup settings remain fixed.
import {readFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
import {save} from './ensemble.mjs'
function data(name,must=()=>true){
 const x=readFileSync(new URL(name,import.meta.url)),s=name.endsWith('.gz')?gunzipSync(x):x
 const [header,...lines]=s.toString().trim().split(/\r?\n/),keys=header.split(',')
 return lines.filter(must).map(r=>Object.fromEntries(r.split(',').map((v,i)=>[keys[i],isNaN(+v)?v:+v])))
}
const decisions=data('choices.csv'),final=data('forecasts.csv.gz',s=>s.split(',',13)[11]==='480')
const paths=data('prefixes.csv').filter(r=>r.wait===0&&r.id<100000)
const output=[]
function compare(regime,contrast,rows,quantity,mean=true){
 const bins=Array.from({length:128},()=>[0,0])
 for(const r of rows){const a=bins[r.seed-275100];a[0]+=quantity(r);a[1]++}
 const total=bins.reduce((s,a)=>s+a[0],0),norm=mean?rows.length:1
 const delta=total/norm,list=[]
 let state=9577
 for(let j=0;j<5000;j++){
    let x=0,n=0
    for(let i=0;i<128;i++){
       state=16807*state%2147483647
       const pair=bins[Math.floor(128*state/2147483647)]
       x+=pair[0];n+=pair[1]
    }
    list.push(mean?x/n:x)
 }
 list.sort((a,b)=>a-b)
 const omit=bins.map(([v,k])=>(total-v)/(mean?norm-k:1))
 output.push({regime,contrast,n:rows.length,delta,q025:list[124],q975:list[4874],omitMin:Math.min(...omit),omitMax:Math.max(...omit)})
}
for(const regime of ['standard','post']){
 const c=decisions.filter(r=>r.regime===regime),f=final.filter(r=>r.regime===regime)
 assert.equal(f.length,5*c.length)
 for(const model of ['flip','nonflip','random','latest']){
   const z=f.filter(r=>r.model===model)
   const inner=new Map(f.filter(r=>r.model==='inner').map(r=>[r.id,r]))
   for(const metric of ['correct','brier','flipLoss','remoteLoss'])compare(regime,model+' minus inner '+metric,z,r=>r[metric]-inner.get(r.id)[metric])
 }
 const latest=f.filter(r=>r.model==='latest'),flip=new Map(f.filter(r=>r.model==='flip').map(r=>[r.id,r]))
 compare(regime,'latest minus flip correct',latest,r=>r.correct-flip.get(r.id).correct)
 const choose=new Map()
 for(const r of c){
    const b=choose.get(r.incLaunch)??[0,0];b[0]+=r.choose;b[1]++
    choose.set(r.incLaunch,b)
 }
 compare(regime,'net points above hold',c,r=>r.net100*r.choose/100,false)
 // Conditional contrast at fixed computed cost-group treatment fractions.
 compare(regime,'net points above matched',c,r=>{
    const [w,n]=choose.get(r.incLaunch)
    return r.net100*(r.choose-w/n)/100
 },false)
 if(regime==='post'){
    assert.equal(c.length,paths.length)
    for(let i=0;i<c.length;i++){
       const a=c[i],p=paths[i]
       assert.deepEqual([a.seed,a.D,a.b,a.mode,a.calendar,a.offer,a.net100],[p.seed,p.D,p.b,p.mode,p.calendar,p.start,p.origNet100])
       a.mean=p.net100_mean
    }
    compare(regime,'future mean points above hold',c,r=>r.mean*r.choose/100,false)
    compare(regime,'future mean points all',c,r=>r.mean/100,false)
 }
}
save('uncertainty.csv',output)
console.log('Forecast contrasts',output.length,'prefixes checked',paths.length)
