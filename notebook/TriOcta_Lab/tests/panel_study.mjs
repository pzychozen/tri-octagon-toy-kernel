// Two face probes. No fitting on interventions, repeat starts, bearings or noise.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {gzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
import {frame} from '../web/cube-math.js'
import {portalPhysics as P} from '../web/portal-math.js'
import {fit,predict,score,wrapped} from '../web/portal-mirror.js'
import {windows,returnRows,pairPhase} from '../web/portal-return.js'
import {panelMap,readPanels,preparePanel,intervene,sendPanel,delays,outputs,probes,randomInput} from '../web/portal-panel.js'
const src=new URL('../../042_Portal_Geometry/gated_pair/',import.meta.url)
const dir=new URL('panels/',src)
mkdirSync(dir,{recursive:true})
const save=(name,t)=>writeFileSync(new URL(name,dir),t)
const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const F=frame({vertices:ref.shell,faces:ref.faces}),map=panelMap(F),plan=windows(F)
const seed=42046097,fresh=42096071,rows=returnRows(seed).concat(returnRows(fresh).slice(0,512))
const cohorts={test:[256,768],repeat:[768,1280]},archive=[]
const errors={samples:0,small:0,power:0,cross:0,phase:0,minimum:Infinity,previous:0,exchanged:0}
const scores=['clock,wait,mode,probe,cohort,stage,correct,unresolved,wrong,accuracy,abs_min_margin,abs_median_margin,median_abs_sign_gap,max_abs_sign_gap,correct_vs_exchanged_sign']
const noise=['clock,source,sigma,correct,unresolved,wrong,accuracy']
const med=a=>{const r=[...a].sort((x,y)=>x-y);return (r[r.length/2]+r[r.length/2-1])/2}
function margin(v,rule){
  const x=wrapped(v-rule.center)
  let tree=rule.rule,dist=Infinity
  while(typeof tree!=='number'){
    dist=Math.min(dist,Math.abs(x-tree.cut))
    tree=x<tree.cut?tree.low:tree.high
  }
  return Number.isFinite(dist)?dist:null
}
function summarize(v,r){
  const values=v.map((x,j)=>[x,2*(j%2)-1]),stats=score(values,r)
  const gap=v.filter((_,j)=>j%2).map((x,i)=>Math.abs(x-v[2*i]))
  const margins=v.map(x=>margin(x,r))
  return {...stats,min:margins[0]==null?null:Math.min(...margins),median:margins[0]==null?null:med(margins),gap:med(gap),peak:Math.max(...gap)}
}
for(const [id,clock] of ['sync','ind'].entries()){
  const prev=new Map(readFileSync(new URL('return/return_'+id+'.csv',src),'utf8').trim().split(/\r?\n/).slice(1).map(s=>{
    const a=s.split(',').map(Number);return [a[0]+'_'+a[1],a]
  }))
  const captures=[],data=[],blocked=[]
  for(const [i,r] of rows.entries()){
    for(const sign of [-1,1]){
      const states=preparePanel(r,plan,clock,sign)
      // With blocked writes and a sign-blind reset both branches are identical.
      const block=sign===-1?preparePanel(r,plan,clock,sign,true):blocked.at(-1)
      data.push(states);blocked.push(block)
      for(const s of states){
        const m=readPanels(s.src,map),d=pairPhase(s.src)
        errors.samples++;errors.small+=+!m.valid
        errors.power=Math.max(errors.power,m.powerError);errors.cross=Math.max(errors.cross,m.crossError)
        errors.phase=Math.max(errors.phase,Math.abs(wrapped(d-m.fromPower)))
        errors.minimum=Math.min(errors.minimum,...m.magnitudes)
        if(i<768){
          const a=prev.get(i+'_'+s.wait),j=sign===1?1:0
          errors.previous=Math.max(errors.previous,Math.abs(a[j+2]-d),Math.abs(a[j+4]-s.baseline[0]),Math.abs(a[j+6]-s.baseline[1]))
        }
        if(sign===1)assert.deepEqual(s.dest,data.at(-2)[delays.indexOf(s.wait)].dest)
        captures.push(JSON.stringify({i,sign,wait:s.wait,outer:s.src,reset:s.dest,D:d,P:m.powers,cross:m.cross}))
      }
    }
  }
  save(clock+'.jsonl.gz',gzipSync(captures.join('\n')+'\n'))
  console.log(clock,'captured',errors)
  assert(errors.small===0&&errors.phase<1e-13&&errors.previous<1e-14&&errors.cross<1e-13&&errors.power<1e-13)
  const trials=['pair,sign,mode,probe,P0,P1,P2,D,first_rho,at_close,plus256,prediction,abs_margin']
  for(const [w,wait] of delays.entries()){
    const clean=data.map(r=>r[w])
    for(const mode of Object.keys(outputs)){
      const primary=mode==='p1'||mode==='native'
      const run={clock,wait,mode,probes:{}}
      const test=(probe,indices)=>{
        const result=indices.map(i=>{
          const a=probe==='out'?blocked[i][w]:clean[i]
          const src=intervene(a.src,probe,clean[i^1].src,Math.PI*rows[i>>1][0].donor)
          if(probe==='swap'){
            errors.exchanged=Math.max(errors.exchanged,Math.abs(wrapped(pairPhase(src)-pairPhase(clean[i^1].src))))
            assert(errors.exchanged<1e-13)
          }
          const z=sendPanel(src,a.dest,plan,map,mode,{blocked:probe==='back'})
          if(mode==='native'&&probe==='clean')assert.deepEqual([z.close,z.late],a.baseline)
          return {...z,src,D:pairPhase(src)}
        })
        const fields=['D','first','close','late']
        if(probe==='clean')run.rules=Object.fromEntries(fields.map(k=>[k,fit(result.slice(0,512).map((r,i)=>[r[k],2*(i%2)-1]))]))
        const summary={}
        for(const [name,[a,b]] of Object.entries(cohorts)){
          const slice=result.slice(2*a,2*b)
          const stage={}
          for(const k of fields){
            const m=summarize(slice.map(y=>y[k]),run.rules[k])
            stage[k]=m
            scores.push([clock,wait,mode,probe,name,k,m.correct,m.ties,m.wrong,m.accuracy,m.min,m.median,m.gap,m.peak,probe==='swap'?m.wrong:''].join(','))
          }
          if(['back','out'].includes(probe))assert.equal(stage.late.peak,0)
          summary[name]=stage
        }
        if(wait===4096){
          for(const [i,r] of result.entries()){
            const m=readPanels(r.src,map)
            trials.push([i>>1,2*(i%2)-1,mode,probe,...m.powers,r.D,r.first,r.close,r.late,predict(r.late,run.rules.late),margin(r.late,run.rules.late)].join(','))
          }
        }
        if(probe==='clean'&&mode==='p1'&&wait===4096){
          const batch=result.slice(1536),random=batch.map((_,j)=>randomInput(976123+j))
          run.noise={}
          for(const source of ['bearing','measurement','broadcast']){
            const levels=source==='broadcast'?[0,1e-9,1e-8,1e-7,1e-6,1e-5]:[0,1e-13,1e-12,1e-11,1e-10,1e-9]
            run.noise[source]=levels.map(sigma=>{
              const v=batch.map((y,j)=>{
                const rand=random[j],dest=clean[1536+j].dest.map(P.copy)
                if(source==='measurement')return wrapped(y.late+sigma*rand.meter)
                if(source==='bearing'){
                  P.transform(dest[0],'turn',sigma*rand.u);P.transform(dest[1],'turn',sigma*rand.v)
                }
                return sendPanel(y.src,dest,plan,map,mode,{random:rand,noise:source==='broadcast'?sigma:0}).late
              })
              const m=summarize(v,run.rules.late)
              noise.push([clock,source,sigma,m.correct,m.ties,m.wrong,m.accuracy].join(','))
              return {sigma,...m}
            })
          }
        }
        run.probes[probe]=summary
      }
      const indices=clean.map((_,i)=>i)
      for(const probe of primary?Object.keys(probes):['clean'])test(probe,indices)
      if(wait===4096)console.log(clock,mode,Object.entries(run.probes).map(([k,m])=>[k,m.test.late.correct,m.test.late.ties,m.test.late.wrong,m.repeat.late.accuracy]))
      archive.push(run)
    }
  }
  save(clock+'_trials.csv.gz',gzipSync(trials.join('\n')+'\n'))
}
save('scores.csv',scores.join('\n')+'\n')
save('noise.csv',noise.join('\n')+'\n')
save('checks.json',JSON.stringify({seed,fresh,errors,map},null,2))
writeFileSync(new URL('../web/portal-panel-data.json',import.meta.url),JSON.stringify({seed,fresh,errors,archive}))
console.log(errors)
