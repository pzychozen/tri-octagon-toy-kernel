// Produce a self-contained offline reader. All displayed counts come from the CSVs.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const path=f=>new URL(f,import.meta.url)
const read=f=>readFileSync(path(f),'utf8').replaceAll('\r','')
function rows(f){
 const [h,...lines]=read(f).trim().split('\n'),keys=h.split(',')
 return lines.map(s=>Object.fromEntries(s.split(',').map((x,i)=>[keys[i],x!==''&&Number.isFinite(+x)?+x:x])))
}
const data={probe:rows('trace/results.csv'),runs:rows('summary.csv').filter(r=>r.window==='all').map(r=>{
 const {condition,rule,sent,heard,ownYes,falseYes,flips,own,foreign}=r
 return {condition,rule,sent,heard,ownYes,falseYes,flips,own,foreign}
}),ticks:{},match:[]}
for(const r of rows('example.csv')){
 const key=r.condition+'-'+r.rule
 ;(data.ticks[key]??=[]).push([r.tick,r.matches,r.heard,r.flip])
}
for(const cohort of ['initial','replication','g660']){
 const a=rows('matched.csv').filter(r=>r.cohort===cohort)
 const total=k=>a.reduce((s,r)=>s+r[k],0)
 data.match.push([a.length,...['side_contacts','table_contacts','table_matches','only_side_matches','only_table_matches','only_side_contacts','only_table_contacts','side_only_after_last_possible'].map(total)])
}
const html=read('template.html').replace('/*DATA*/null',JSON.stringify(data))
if(process.argv.includes('--write'))writeFileSync(path('Encounter.html'),html)
else assert.equal(read('Encounter.html')===html,true)
console.log('Offline reader checked',data.probe.length,data.runs.length,Object.keys(data.ticks).length)
