// Run with GUARD15_WRITE=1 once to emit the bank, otherwise compare current evidence.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {prepare,rollback} from './prepare.mjs'
const records=[],rows=[],joint=new Map()
for(let i=0;i<192;i++){
 const {s,g,layout,old,h,a,b,fav,f,A,B,second,spin,post,mark}=prepare(i)
 records.push({h,a,b,fav,f:structuredClone(f)})
 const k=3*a+b
 joint.set(k,(joint.get(k)??0)+1)
 const ret=rollback(s,g,layout,old)
 rows.push({h,index:g.index,second,fav,a,b,A:A.header,B:B.header,countsA:A.counts,countsB:B.counts,
  margin:Math.min(A.margin,B.margin),dc6:A.shift,dc2:B.shift,dc4:mark.dc4,deg:mark.deg,spin,
  minDeg:post.margin,gap:post.gap,gain:post.gain,map:post.map,edge:post.edge,
  restoredGain:ret.gain,restoredMap:ret.map})
}
assert.equal(joint.size,6);assert([...joint.values()].every(n=>n===32))
assert.equal(new Set(rows.map(x=>x.second)).size,192)
const keys=Object.keys(rows[0])
for(const [name,data] of Object.entries({'bank.json':JSON.stringify(records)+'\n','teaching.csv':[keys.join(','),...rows.map(x=>keys.map(k=>x[k]).join(',')),''].join('\n')})){
 const path=new URL(name,import.meta.url)
 if(process.env.GUARD15_WRITE==='1')writeFileSync(path,data)
 else assert.equal(readFileSync(path,'utf8').replaceAll('\r','')===data,true,name)
}
console.log('192 live pairs. Six ordered pairs, 32 each.',{minGap:Math.min(...rows.map(x=>x.margin)),maxGapError:Math.max(...rows.map(x=>x.gap)),minAngle:Math.min(...rows.map(x=>x.minDeg))})
