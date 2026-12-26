import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {avg,ci,sum} from '../NGI_13_20261226/common.mjs'
import {cal,angularScan} from './geometry.mjs'
const read=s=>readFileSync(new URL(s,import.meta.url),'utf8').trim().replaceAll('\r','')
const N=230400
const table=s=>{const [h,...r]=read(s).split('\n').map(x=>x.split(','))
 return r.map(row=>Object.fromEntries(h.map((k,i)=>[k,isNaN(+row[i])?row[i]:+row[i]])))}
const names={original:'Lower only',off:'Disconnected',roll:'Turned over',shift30:'Mirror + 30°',inner30:'Inner + 30° · shared scale',
 flip30:'Turned + 30°',trimmed:'Turned + 30° · trimmed',stagger12:'12-way timing',center:'Center · mirror + 30°',
 swap:'Swap · mirror + 30°',lowerOff:'Upper only · 30°',centerRoll:'Center · turned over',swapRoll:'Swap · turned over',rollOnly:'Upper only · turned',
 spread:'Turned · blocks',fill:'Turned · all slots',balanced:'Turned · matched',reversePair:'Reverse odd ticks'}
const parse=s=>Object.fromEntries(read(s+'.txt').split('\n').slice(1).map(line=>{
 const x=JSON.parse(line);return [x.name,x]}))
const old=parse('original'),fresh=parse('fresh'),noisy=parse('noisy'),shifted=parse('shifted')
const round=x=>+x.toFixed(4)
const pct=(k,n)=>n?round(100*k/n):null
const pilot=['original','balanced','spread','fill','reversePair','stagger12','off'].map(id=>{
 const {hit,hitRight,right,ticks,seen,unseen,coverage,active,accuracy,switches}=old[id]
 return {id,label:names[id],n:N,hit,hitRight,right,ticks,coverage,accuracy,seen,unseen,active,changes:round(avg(switches)),
  fresh:fresh[id].accuracy,noisy:noisy[id].accuracy,shifted:shifted[id].accuracy}
})
assert.equal(old.original.right,138452)
assert.equal(old.original.hit,47896)
assert.equal(old.original.hitRight,47166)
assert.equal(old.stagger12.right,205542)
const evidence=table('histories.csv')
const archive=table('../NGI_15_20261226/prediction/histories.csv').filter(r=>r.name==='switch')
function group(trit,cap){
 const rows=evidence.filter(r=>r.trit===trit&&r.cap===cap)
 const base=rows.filter(r=>r.id==='original')
 if(!cap)assert(base.every((x,i)=>x.h===archive[i].h&&x.score===archive[i][trit?'trit':'doubt']))
 return [...new Set(rows.map(r=>r.id))].map(id=>{
  const sample=rows.filter(r=>r.id===id)
  const total=k=>sum(sample.map(s=>s[k]))
  assert.equal(sample.length,192);assert.equal(total('maskErrors'),0)
  const right=total('score'),hit=total('hit'),hitRight=total('hitRight'),ticks=total('ticks')
  assert(sample.every((s,i)=>s.h===base[i].h&&s.undo&&s.hold&&(!cap||s.ticks===cap)))
  const diff=ci(sample.map((s,i)=>(s.score-base[i].score)/12)).map(round)
  return {id,label:names[id],n:N,hit,hitRight,right,ticks,coverage:pct(hit,N),accuracy:pct(right,N),
    seen:pct(hitRight,hit),unseen:pct(right-hitRight,N-hit),active:pct(ticks,12*N),
    changes:round(total('changes')/7680),scheduled:round(total('offered')/7680),diff,correct:total('correct'),wrong:total('wrong'),
    pause:total('pause'),switched:total('switched'),falseSwitch:total('falseSwitch'),votes:total('votes'),misvotes:total('misvotes'),
    hold:total('hold'),undo:total('undo')}
 })
}
const uncued=group(0,0),trit=group(1,0),capped=group(0,1500)
const file=new URL('summary.json',import.meta.url)
const data={pilot,uncued,trit,capped,...angularScan(),holds:sum(evidence.map(r=>r.hold)),undos:sum(evidence.map(r=>r.undo))}
const bytes=JSON.stringify(data,null,2)+'\n'
if(process.argv.includes('--check'))assert.equal(bytes===read('summary.json')+'\n',true)
else writeFileSync(file,bytes)
for(const a of [uncued,capped])console.table(a.map(({id,accuracy,active,coverage,seen,unseen,changes,diff})=>({id,accuracy,active,coverage,seen,unseen,changes,diff:diff.join(' ')})))
console.log('Checks',data.holds,data.undos)
