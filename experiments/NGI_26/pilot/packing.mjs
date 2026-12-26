// One logically grouped counter adjustment per sign change.
// Old NGI 25 code words are required for p=+1. Other digits are X=2.
// Each negative word must differ from its positive partner by one group.
// If another 0/1 bit were used it would collide with an old positive word.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const bins=new Map()
const plus=Array.from({length:8},(_,i)=>[1-(i&1),1-(i>>1&1),1-(i>>2)])
for(let trial=0;trial<3**8;trial++){
 const changes=plus.map((_,i)=>Math.floor(trial/3**i)%3)
 const words=plus.concat(plus.map((v,i)=>v.with(changes[i],2)))
 const lookup=new Map(words.map((v,i)=>[v.join(''),i]))
 if(lookup.size!==16)continue
 const costly=changes.filter(x=>x===2).length
 let declined=0,signOnly=0,pinOnly=0,both=0
 for(const [i,v] of words.entries())for(const j of [0,1,2])for(const offset of [1,2]){
    const k=lookup.get(v.with(j,(v[j]+offset)%3).join(''))
    if(k===undefined)declined++
    else if((k^i)===8)signOnly++
    else if((k^i)&8)both++
    else pinOnly++
 }
 assert.equal(signOnly,16);assert.equal(signOnly+pinOnly+both+declined,96)
 const key=[costly,declined,pinOnly,both].join(',')
 const r=bins.get(key)??{costly,meanWrites:1+costly/4,declined,signOnly,pinOnly,both,valid:0,sample:changes.map(x=>'ABC'[x]).join('')}
 r.valid++
 bins.set(key,r)
}
const rs=Array.from(bins.values()).sort((a,b)=>a.costly-b.costly||b.declined-a.declined||a.both-b.both)
const head=rs.filter(r=>!r.costly)
assert(head.every(r=>r.declined===24))
assert.equal(head.reduce((n,r)=>n+r.valid,0),4)
assert.equal(rs.reduce((n,r)=>n+r.valid,0),828)
assert.equal(Math.max(...rs.map(r=>r.declined)),32)
const text=[Object.keys(rs[0]),...rs.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
const file=new URL('packing.csv',import.meta.url)
if(process.argv.includes('--write'))writeFileSync(file,text)
else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),text)
console.log('Valid codes',rs.reduce((n,r)=>n+r.valid,0),'max declined',Math.max(...rs.map(r=>r.declined)))
console.table(rs)
