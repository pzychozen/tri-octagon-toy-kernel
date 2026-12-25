/* Recreate the small, labelled 043 × 044 data release from the clock geometry.
   Optional port selects the serving lab's live mesh. No application state is written. */
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame,ratio} from '../web/cube-math.js'
import {gate,lower,upper,triple,tripleAngle,intervals,grid,gateCoefficients} from '../web/inner-gate.js'
import {trial} from '../web/gate-trial.js'

const folder=new URL('../../043_Monster_Cube/inner_gate/',import.meta.url)
const ref=JSON.parse(readFileSync(new URL('../geometry.json',folder)))
const port=process.argv[2]
assert(!port||/^\d+$/.test(port))
const mesh=port?(await(await fetch('http://127.0.0.1:'+port+'/api/init')).json()).mesh:{vertices:ref.shell,faces:ref.faces}
const F=frame(mesh)
const put=(file,data)=>writeFileSync(new URL(file,folder),data+'\n')
const scales=[.78,lower,.84,upper,.97,triple,.99]
const report={
  mesh:port?'TriOcta Lab /api/init':'043 geometry.json',
  units:'Degrees for relative angles. Divide shell-local coordinates and lengths by instantaneous outer panel width. Ordered events list flag IDs by panel. A touch has zero strict crossings.',
  thresholds:{lower,upper,triple,tripleAngle},
  scales:scales.map(s=>{
    const w=intervals(s)
    return {s,...w,secPerWindowAt15:{uniform:4*w.coverage,eased:4*w.easedCoverage},binary:gateCoefficients(w.coverage)}
  }),
  grids:[],poses:[],receivers:[]
}
for(const direction of [1,-1])for(const n of [72,144,360,720,1440])for(const offset of [0,180/n]){
  const {events,...meta}=grid(F,.84,n,offset,direction)
  assert(events.every(v=>v.ids.every(q=>q.length===v.ids[0].length)))
  report.grids.push({...meta,...(n===144?{events}:{})})
}
const rows=['s,theta_deg,panel,flag,reverse,circle,from_vertex,to_vertex,gap_per_width,active,tangent,roots,first_u,last_u,min_margin_per_width']
for(const [s,angles] of [[.78,[30]],[lower,[30]],[.84,[28,28.5,30,31.5,32,90,150,210,270,330]],[upper,[0]],[.97,[0,30]],[triple,[tripleAngle]],[.99,[0,tripleAngle,30,60-tripleAngle]]]){
  for(const theta of angles){
    const {inner,wireGap,panels}=gate(F,s,theta)
    const selected=panels.map(({arcs,...panel})=>{
      for(const a of arcs){
        const cuts=a.cuts
        rows.push([s,theta,panel.panel,a.id,a.partner,a.circle.replace('−','-'),a.start,a.end,a.gap,+a.active,+a.tangent,cuts.length,
          cuts[0]?.u,cuts[1]?.u,cuts.length?Math.min(...cuts.map(c=>c.margin)):''].join(','))
      }
      return {...panel,contacts:arcs.filter(a=>a.cuts.length)}
    })
    report.poses.push({s,theta,relativeSize:ratio(theta),radius:inner.r,wireGap,panels:selected})
  }
}
for(const s of [.78,.84,.97])for(const pulse of [true,false])for(const decay of [0,.98]){
  const {test,...params}=trial(s,decay,.15,pulse,42)
  report.receivers.push({...params,test:test.map(({example,...r})=>r)})
}
put('results.json',JSON.stringify(report,null,2))
put('arcs.csv',rows.join('\n'))
console.log('Wrote',rows.length-1,'arc rows,',report.grids.length,'grid comparisons and',report.receivers.length,'isolated batches.')
console.table(report.scales.map(q=>({s:q.s,opening:q.entry,angle:q.coverage,eased:q.easedCoverage,three:q.weights[3]})))
console.table(report.receivers.find(q=>q.s===.84&&q.pulse&&q.decay===.98).test)
