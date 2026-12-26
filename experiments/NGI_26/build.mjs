// Pack the observed traces and small summary tables into a self-contained replay.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
const path=f=>new URL(f, import.meta.url)
const read=f=>readFileSync(path(f),'utf8').replaceAll('\r','').trimEnd()
function table(f){
  const text=f.endsWith('.gz')?gunzipSync(readFileSync(path(f))).toString().replaceAll('\r','').trimEnd():read(f)
  const [header,...lines]=text.split('\n'), keys=header.split(',')
  return lines.map(line=>Object.fromEntries(line.split(',').map((x,i)=>[keys[i],x===''||isNaN(+x)?x:+x])))
}
const single=table('pilot/single.csv'),trace=table('pilot/trace.csv'),two=table('pilot/two.csv')
const swaps=table('pilot/swaps.csv'),accuracy=table('futures/accuracy.csv'),rolling=table('futures/rolling.csv')
const overview=table('futures/overview.csv').filter(x=>x.calendar==='all')
const paths=table('futures/prefixes.csv').filter(x=>x.n===2048)
const draws=table('futures/draws.csv.gz')
assert.deepEqual(single.map(x=>[x.old,x.changed,x.repair]),[[30,103,30],[100,27,100]])
assert.equal(trace.length,66)
assert.equal(two.find(r=>r.seed===115100&&r.h===480).change,-3)
assert.deepEqual(swaps.filter(r=>r.seed===115100).map(r=>[r.from,r.end,r.contacts]),[[1023,1723,118]])
assert.equal(paths.length,4)
for(const p of paths){
 const d=draws.filter(r=>r.id===p.id&&r.wait===p.wait)
 assert.equal(d.length,2048)
 assert.equal(d.reduce((a,r)=>a+r.gain,0)/d.length,p.effects_mean)
 p.gains=d.map(r=>r.gain).sort((a,b)=>a-b)
 assert.equal(p.gains[0],p.effects_low)
 assert.equal(p.gains.at(-1),p.effects_high)
}
assert.equal(rolling.length,88)
for(const r of rolling)for(const s of [r.none+r.a+r.b+r.c,r.innerNone+r.innerA+r.innerB+r.innerC]) assert(Math.abs(s-1)<1e-10)
for(const regime of ['post','standard'])for(const age of [120,240,360,480]){
 const rows=accuracy.filter(x=>x.age===age&&x.regime===regime)
 assert.equal(rows.length,5)
 assert.equal(new Set(rows.filter(x=>x.model!=='inner').map(x=>x.writes)).size,1)
}
const comparison=table('disagreement.csv')
assert.equal(comparison.length,40)
const json=JSON.stringify({comparison,single,trace,two,swaps,accuracy,rolling,overview,paths}).replaceAll('<','\\u003c')
const out=read('viewer.html').replace('/*DATA*/null',json)
if(process.argv.includes('--write'))writeFileSync(path('Echo.html'),out+'\n')
else assert.ok(read('Echo.html')===out,'Refresh with node build.mjs --write')
console.log('Verified',trace.length,'snapshots,',rolling.length,'rolling forecasts,',paths.length*2048,'paired draws and',accuracy.length,'held-out summary rows.')
