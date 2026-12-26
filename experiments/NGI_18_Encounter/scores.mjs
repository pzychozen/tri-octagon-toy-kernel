import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=file=>readFileSync(new URL(file,import.meta.url),'utf8').trim().split(/\r?\n/)
const [h,...lines]=read('histories.csv'),keys=h.split(',')
const rows=lines.map(s=>Object.fromEntries(s.split(',').map((v,i)=>[keys[i],isNaN(+v)?v:+v])))
const pool=new Map()
for(const r of rows){
 const id=[r.seed===24?'demo':'test',r.condition,r.window,r.rule].join('/')
 if(!pool.has(id))pool.set(id,[])
 pool.get(id).push(r)
}
const sum=(rs,k)=>rs.reduce((s,r)=>s+r[k],0)
function diff(x,y,fn){
 const ds=x.map((r,i)=>{assert.equal(r.seed,y[i].seed);assert.equal(r.sent,y[i].sent);return fn(r)-fn(y[i])})
 const n=ds.length,d=ds.reduce((s,v)=>s+v,0)/n
 const se=Math.sqrt(ds.reduce((s,v)=>s+(v-d)**2,0)/(n*(n-1)))
 return [d,d-1.96*se,d+1.96*se,ds.filter(v=>v>0).length,ds.filter(v=>v===0).length,ds.filter(v=>v<0).length]
}
const results=[]
for(const [id,x] of pool){
 const [group,condition,window,rule]=id.split('/')
 if(group!=='test')continue
 const r={condition,window,rule,preparations:x.length}
 assert.equal(x.length,96)
 for(const k of keys.slice(4))r[k]=sum(x,k)
 const pref=[group,condition,window,''].join('/')
 for(const against of ['hold','always','ifYes','ifNo','blind','sham','fitFixed','fitSide','touch','touchWithBit','learn']){
    const y=pool.get(pref+against)
    const D=diff(x,y,q=>q.ownYes)
    for(const [i,k] of ['delta','low','high','win','tie','loss'].entries())r[k+'_'+against]=+D[i].toFixed(5)
 }
 results.push(r)
}
const cols=Object.keys(results[0]),text=[cols.join(','),...results.map(r=>cols.map(k=>r[k]).join(','))].join('\n')+'\n'
const path=new URL('summary.csv',import.meta.url)
if(process.argv.includes('--write'))writeFileSync(path,text)
else assert.equal(read('summary.csv').join('\n')+'\n',text)
for(const r of results.filter(x=>x.window==='all'&&(x.condition==='base'||x.rule==='learn'||x.rule==='fitTable')))
 console.log([r.condition,r.rule,r.sent,r.heard,r.ownYes,r.falseYes,r.flips,r.delta_always,r.delta_blind,r.delta_fitSide].join(' '))
