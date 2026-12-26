// Hold decisions fixed. Test the 047 readers on exactly the same returned packets.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {loadPair} from './route.mjs'
const lab=new URL('../../notebook/TriOcta_Lab/',import.meta.url)
const {compareReturns}=await import(new URL('web/return-identity.js',lab))
const rows=readFileSync(new URL('wake-log.csv',import.meta.url),'utf8').trim().replaceAll('\r','').split('\n')
const head=rows.shift().split(',')
const out=['seed,t,relative,foreignRelative,bearing,foreignBearing,parity,foreignParity']
const stats={}
for(const row of rows){
 const x=Object.fromEntries(row.split(',').map((v,i)=>[head[i],Number(v)]))
 if(!x.success)continue
 const pair=loadPair(process.argv[2],x.seed),now=pair.own.omega[x.arrival]
 const scores=['relative','bearing','parity'].map(mode=>[pair.own,pair.other].map(y=>compareReturns(now,y.omega[x.t],mode,15)))
 assert.deepEqual(scores[0].map(v=>+v.accepted),[x.own,x.foreign])
 out.push([x.seed,x.t,...scores.flat().map(v=>v.score)].join(','))
 for(const bin of ['all',x.seed<12000?'first':'repeat']){
    const data=stats[bin]??={}
    for(const [method,idx] of Object.entries({relative:[0],bearing:[1],parity:[2],both:[0,1],withParity:[0,2],all:[0,1,2]})){
       const [a,b]=[0,1].map(j=>idx.every(i=>scores[i][j].accepted))
       const totals=data[method]??=[0,0,0,0]
       totals[0]++;totals[1]+=+a;totals[2]+=+b;totals[3]+=+(a&&b)
    }
 }
}
assert.deepEqual(stats.all.relative,[122,116,48,45])
console.log('contacts, own, foreign, both',stats)
const url=new URL('identity.csv',import.meta.url),text=out.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(url,text)
else assert.equal(readFileSync(url,'utf8').replaceAll('\r',''),text)
