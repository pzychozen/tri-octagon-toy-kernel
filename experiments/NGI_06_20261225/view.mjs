import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const sample=(s,k)=>JSON.parse(readFileSync('results/original/'+s+'.json','utf8')).examples[k]
const trial=sample('cap9','adjust')
const actions=[sample('basic','fail'),trial,sample('edges','adjust')]
const data={axes:trial.axes,arc:trial.oldSignal,old:trial.old.map(x=>x.gain),
  choices:actions.map(t=>{
    assert(t.group===0&&t.code===7&&t.j===0)
    return {r:t.action.r,gains:t.after.map(x=>x.gain),aspect:t.action.aspect,normal:t.action.normal}
  }),min:trial.action.lo,max:trial.action.hi}
const template=readFileSync('view.template','utf8')
writeFileSync('Inspect_edges.html',template.replace('TRIAL_DATA',JSON.stringify(data)))
