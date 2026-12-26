// Additional comparison prompted by the equal totals in histories.csv.
// Rules 2 and 3 are frozen before testing the replication or changed coupling.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,tape,run} from './observer.mjs'
const dir=process.argv[2]
const ruleNames=['always','hold','learn','blind','touch',2,3]
const rows=['cohort,seed,sent,ceiling_independent,side_contacts,table_contacts,side_matches,table_matches,only_side_contacts,only_table_contacts,only_side_matches,only_table_matches,side_only_after_last_possible,side_only_after_last_match,flips_table,flips_side,always,hold,learn,blind,touch']
for(const seed of [...Array.from({length:96},(_,i)=>4100+2*i),...Array.from({length:128},(_,i)=>6100+i)]){
 const cohort=seed<6100?'initial':seed<6164?'replication':'g660'
 const A=read(dir,seed)
 const T=tape(A,A,seed,{delay:15,origin:30,reader:'relative',mixed:false})
 const transcripts=[],counts=[]
 for(const rule of ruleNames){
    const log=[]
    const r=run(T,rule,log).all
    counts.push(r)
    if(typeof rule==='number')transcripts.push(log)
 }
 const [a,b]=transcripts,[table,side]=counts.slice(-2)
 assert.equal(a.length,b.length)
 // Even an unconstrained sign cannot deliver a relative match if neither sign
 // gives access at a tick whose payload passes the test.
 const possible=T.frames.flatMap((f,t)=>f.match&&f.mask?[t]:[])
 const last=possible.at(-1)??-1
 const final=b.filter(x=>x[3]===1).at(-1)?.[0]??-1
 let sc=0,tc=0,sm=0,tm=0,late=0,after=0
 for(let i=0;i<a.length;i++){
   const t=a[i][0],x=a[i][3],y=b[i][3]
   assert.equal(t,b[i][0])
   if(y>=0&&x<0){sc++;if(t>last)late++;if(t>final)after++}
   if(x>=0&&y<0)tc++
   if(y===1&&x!==1)sm++
   if(x===1&&y!==1)tm++
 }
 assert.equal(side.heard-table.heard,sc-tc)
 assert.equal(side.ownYes-table.ownYes,sm-tm)
 assert(counts.every(q=>q.ownYes<=possible.length))
 rows.push([cohort,seed,side.sent,possible.length,side.heard,table.heard,side.ownYes,table.ownYes,sc,tc,sm,tm,late,after,table.flips,side.flips,...counts.slice(0,5).map(c=>c.ownYes)].join(','))
}
const dest=new URL('matched.csv',import.meta.url),out=rows.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(dest,out)
else assert.equal(readFileSync(dest,'utf8').replaceAll('\r',''),out)
for(const key of ['initial','replication','g660']){
 const subset=rows.filter(s=>s.startsWith(key+',')).map(s=>s.split(',').map(Number))
 console.log(key,subset.length,rows[0].split(',').slice(2).map((f,i)=>f+'='+subset.reduce((s,r)=>s+r[i+2],0)).join(' '))
}
