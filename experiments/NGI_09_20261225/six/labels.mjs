import assert from 'node:assert/strict'
import {axesAt,label} from './orientation.mjs'
import {writeFileSync} from 'node:fs'
const rows=[]
import {model,fixedScale} from '../../NGI_08_20261225/natural/local.mjs'
import {pose,gate} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
for(let k=0;k<6;k++){
 const theta=30+60*k
 const d=pose(model,fixedScale,theta).axes.map(axis=>axis.reduce((s,c,i)=>s+c*model.panels[0].n[i],0))
 rows.push({k,projections:d,arcs:gate(model,fixedScale,theta).panels[0].active})
 assert.equal(label(axesAt(k*60)),null)
 for(let i=0;i<6000;i++)assert.equal(label(axesAt(60*k+(i+.5)/100)),k)
}
console.log('36,000 interior projection orders matched, 6 boundaries unresolved')
writeFileSync('labels.json',JSON.stringify(rows,null,2)+'\n')
