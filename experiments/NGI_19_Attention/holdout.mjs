// Freeze the original 047 cutoffs and quietJoint rule. Grade after routing.
// Use fresh seeds. Re-run earlier cohorts solely to cross-check implementation.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {loadPair,calendar,replay} from './route.mjs'
import {read} from '../NGI_18_Encounter/observer.mjs'
const lab=new URL('../../notebook/TriOcta_Lab/',import.meta.url)
const {compareReturns}=await import(new URL('web/return-identity.js',lab))
const dir=process.argv[2], out=['seed,scope,source,n,relative,bearing,parity,r_b,r_p,b_p,all']
const sum={}
function rotate(v){return v.map((x,i)=>i%2?v[i-1]:-v[i+1])}
for(const start of [14100,10100,12100])for(let seed=start;seed<start+128;seed++){
  const pair=loadPair(dir,seed),c=calendar(pair,15,30),probes=new Set(),fresh=start===14100
  let turn=-1
  const r=replay(c,'align',-1,true,v=>{
    if(Math.floor(v.t/12)===turn||v.same||!v.high||!v.heard||v.miss<8||v.gapAge<8)return false
    if(Math.floor(v.t%12/2)!==Math.floor(v.t/12)%6)return false
    probes.add(v.t);turn=Math.floor(v.t/12)
    return true
  })
  const alt=fresh?read(dir,14100+(seed-14100+47)%128):null
  const log={}
  for(const scope of fresh?['all','probe']:['probe'])for(const src of fresh?['own','neighbor','offset47','own90']:['own','neighbor'])log[scope+','+src]=Array(8).fill(0)
  function score(scope,source,now,payload){
    const [a,b,c]=['relative','bearing','parity'].map(m=>+compareReturns(now,payload,m,15).accepted)
    const line=[1,a,b,c,a*b,a*c,b*c,a*b*c]
    const key=scope+','+source,cohort=(fresh?'fresh ':'check ')+key
    for(const acc of [log[key]??=line.map(()=>0),sum[cohort]??=line.map(()=>0)])
        line.forEach((v,i)=>acc[i]+=v)
  }
  for(const t of r.hits){
    const i=t-15,now=pair.own.omega[t],own=pair.own.omega[i],other=pair.other.omega[i]
    for(const scope of [...(fresh?['all']:[]),...(probes.has(i)?['probe']:[])]){
        score(scope,'own',now,own)
        score(scope,'neighbor',now,other)
        if(fresh){
          score(scope,'offset47',now,alt.omega[i])
          score(scope,'own90',now,rotate(own))
        }
    }
  }
  if(fresh){
    assert.equal(log['all,own']?.[1]||0,r.counts.own)
    assert.equal(log['all,neighbor']?.[1]||0,r.counts.foreign)
  }
  for(const [key,row] of Object.entries(log))out.push([seed,key,...row].join(','))
}
assert.equal(sum['check probe,own'][7],116)
assert.equal(sum['check probe,neighbor'][7],0)
console.table(sum)
const target=new URL('holdout.csv',import.meta.url),text=out.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(target,text)
else assert.equal(readFileSync(target,'utf8').replaceAll('\r',''),text)
