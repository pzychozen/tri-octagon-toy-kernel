import {readFileSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
import {signature,shiftChannels,cutoffs,compareReturns} from '../web/return-identity.js'
const path=f=>fileURLToPath(new URL('../../047_Torus_Return/identity-'+f,import.meta.url))
const source=execFileSync('python',['-B',path('samples.py')],{encoding:'utf8',maxBuffer:80*1024**2})
const [{ticks,starts,delays},ref,...s]=source.trim().split(/\r?\n/).map(x=>JSON.parse(x))
const {series}=JSON.parse(readFileSync(new URL('../runs/20261224-221506-46baac/result.json',import.meta.url)))
const reg=new Map(ticks.map((k,i)=>[k,i]))
const read=(f,i)=>signature(f,reg.get(i))
const rotate=(v,t)=>v.flatMap((x,i)=>i%2?[]:[x*Math.cos(t)-v[i+1]*Math.sin(t),v[i+1]*Math.cos(t)+x*Math.sin(t)])
for(const k of ticks)assert(signature(series,k).every((x,i)=>Math.abs(x-read(ref,k)[i])<1e-10))
const first=signature(series,0)
assert.equal(signature({mag0:[0],mag1:[0],mag2:[0],arg0:[0],arg1:[0],arg2:[0]},0),null)
assert.equal(signature(series,-1),null)
assert.equal(compareReturns(first,null).valid,false)
assert.equal(compareReturns(null,first).accepted,false)
assert.equal(compareReturns([0,0,0,0,0,0],first).valid,false)
assert.equal(compareReturns(first,rotate(first,Math.PI)).accepted,true)
assert.equal(compareReturns(first,rotate(first,Math.PI),'bearing').accepted,false)
assert.deepEqual(shiftChannels(first,3),first)
assert.equal(s.length,128)
const cuts=[.05,.10,.20,.30,.40,.50,.70,.90,.95,.99,.995,.999,.9995,.9999,.99999,.999999]
const fit={}
for(const mode of ['relative','bearing','parity']){
 const A=cuts.map(t=>({threshold:t,own:0,other:0}))
 let n=0
 for(let j=0;j<32;j+=2)for(const d of [5,15,30])for(const t of starts){
   const u=read(s[j],t+d)
   const a=compareReturns(u,read(s[j],t),mode,d).score,b=compareReturns(u,read(s[j+1],t),mode,d).score
   for(const line of A){line.own+=+(a>=line.threshold);line.other+=+(b>=line.threshold)}
   n++
 }
 const rank=A.slice().sort((a,b)=>(b.own-b.other)-(a.own-a.other)||b.threshold-a.threshold)
 fit[mode]=rank[0].threshold
 console.log(mode,n,A.map(a=>[a.threshold,(50+50*(a.own-a.other)/n).toFixed(3)]))
}
assert.deepEqual(fit,cutoffs)
const windows=['early','middle','late']
const cases=[]
for(let j=32;j<s.length;j+=2)for(const d of delays)for(let k=0;k<starts.length;k++){
 const t=starts[k]
 if(!reg.has(t+d))continue
 const a=read(s[j],t),b=read(s[j+1],t),u=read(s[j],t+d),prev=read(s[j],t-12)
 const align=v=>Math.atan2(v[1]+v[3]+v[5],v[0]+v[2]+v[4])
 const locked=rotate(b,align(a)-align(b))
 for(const mode of Object.keys(fit)){
  const accept=(packet,n=d)=>+compareReturns(u,packet,mode,n).accepted
  const own=accept(a),copy=accept(a.slice()),rotated=accept(rotate(a,Math.PI))
  assert.equal(own,copy)
  if(mode!=='bearing')assert.equal(own,rotated)
  cases.push({mode,d,block:windows[Math.floor(k/64)],pair:(j-32)/2,
    own,other:accept(b),cyclic:accept(shiftChannels(a)),aligned:accept(locked),
    stale:accept(prev),rotated,copy,slip:accept(a,d+1)})
 }
}
function describe(mode,delays,block){
 const subset=cases.filter(c=>c.mode===mode&&delays.includes(c.d)&&(block==='all'||c.block===block))
 if(!subset.length)return
 const n=subset.length
 const hits=key=>subset.reduce((s,v)=>s+v[key],0)
 const byPair=Array(48).fill(0)
 for(const c of subset)byPair[c.pair]+=(c.own-c.other)*50/(n/48)
 const ba=50+50*(hits('own')-hits('other'))/n
 const delta=1.96*Math.sqrt(byPair.reduce((s,p)=>s+(50+p-ba)**2,0)/(48*47))
 const round=x=>+x.toFixed(4)
 return {mode,delay:delays.join('+'),window:block,n,own:hits('own'),other:hits('other'),balanced:round(ba),margin:round(delta),
  cyclic:hits('cyclic'),aligned:hits('aligned'),stale:hits('stale'),rotated:hits('rotated'),copy:hits('copy'),slip:hits('slip')}
}
const lines=[]
for(const d of [[5,15,30],...delays.map(n=>[n])])for(const mode of Object.keys(fit))
 for(const block of ['all',...windows]){
  const q=describe(mode,d,block)
  if(q)lines.push(q)
 }
const csv=[Object.keys(lines[0]),...lines.map(v=>Object.values(v))].map(v=>v.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(path('results.csv'),csv)
else assert.equal(csv===readFileSync(path('results.csv'),'utf8').replaceAll('\r',''),true)
console.log(csv.split('\n').slice(0,13).join('\n'))
const sample=[]
for(const delay of [5,15,30,4096])for(const mode of Object.keys(fit)){
 let own=0,other=0,cyclic=0,n=0
 for(const t of starts){
  if(!reg.has(t+delay))continue
  const cand=signature(series,t),u=signature(series,t+delay)
  const judge=z=>+compareReturns(u,z,mode,delay).accepted
  own+=judge(cand)
  cyclic+=judge(shiftChannels(cand))
  other+=judge(read(s[33],t))
  n++
 }
 sample.push({delay,mode,n,own,cyclic,other})
}
console.table(sample)
const fixture=[Object.keys(sample[0]),...sample.map(q=>Object.values(q))].map(a=>a.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(path('seed24.csv'),fixture)
else assert.equal(fixture===readFileSync(path('seed24.csv'),'utf8').replaceAll('\r',''),true)
