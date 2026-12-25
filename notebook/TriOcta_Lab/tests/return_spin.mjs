import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {frame} from '../web/cube-math.js'
import {fit,score,wrapped} from '../web/portal-mirror.js'
import {returnRows,relay,spinning,contrast} from '../web/portal-return.js'
const json=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)))
const target=new URL('../web/portal-return-data.json',import.meta.url)
const data=json(target),raw=json('../../043_Monster_Cube/geometry.json')
const F=frame({vertices:raw.shell,faces:raw.faces}),rows=returnRows(data.seed),fresh=returnRows(77429123).slice(0,512)
const records=['case,speed,offset,out,back,wait,outer_score,inner_score,correct,ties,wrong,max_gap,frozen_inner_score,reset_sd_1e-12,reset_sd_1e-11,reset_sd_1e-10']
const speeds=[.5,1,2,3,4,5,6,10]
data.speeds=speeds
for(const arm of data.archive){
  arm.constant=[]
  for(const speed of speeds)for(const offset of [0,speed/2]){
    const plan=spinning(F,speed,offset),{wait}=plan
    const trial=pair=>[-1,1].map(s=>relay(pair,plan,s,arm.cfg,false,[wait??0])[0])
    const values=rows.map(trial),held=fresh.map(trial)
    const field=k=>{
      const scalar=a=>a.flatMap(z=>z.map((r,i)=>[r[k],2*i-1]))
      const train=scalar(values.slice(0,256)),rule=fit(train)
      const eval1=score(scalar(values.slice(256)),rule),eval2=score(scalar(held),rule)
      return {...eval1,rule,frozen:eval2}
    }
    const outer=field('outer'),close=field('atClose'),inner=field('inner')
    // Independent reset bearing errors. Clamped dynamics commute with uniform phase rotation.
    const jitter=[1e-12,1e-11,1e-10].map(sd=>score(held.flatMap((z,i)=>{
      const {u,v}=fresh[i][2]
      return z.map((y,j)=>[wrapped(y.inner+sd*(u-v)),2*j-1])
    }),inner.rule).accuracy)
    const delta=values.slice(256).map(([a,b])=>contrast(b,a))
    const max=k=>Math.max(0,...delta.map(d=>Math.abs(d[k])))
    const peak=max('inner'),rho=max('rho'),prox=max('proximity')
    if(wait==null||arm.cfg.blocked||arm.cfg.cut)assert.equal(peak,0)
    if(speed===.5&&offset===0)assert.deepEqual(inner.rule,arm.measurements.find(m=>m.wait===113).inner.rule)
    const gaps=delta.map(d=>Math.abs(d.outer)).sort((a,b)=>a-b)
    const gap=(gaps[255]+gaps[256])/2
    records.push([arm.id,speed,offset,plan.outgoing.length,plan.incoming.length,wait,outer.accuracy,inner.accuracy,inner.correct,inner.ties,inner.wrong,peak,inner.frozen.accuracy,...jitter].join(','))
    arm.constant.push({speed,offset,wait,outer,inner,close,peak,rho,prox,gap,jitter,count:plan.outgoing.length})
  }
}
writeFileSync(target,JSON.stringify(data))
writeFileSync(new URL('../../042_Portal_Geometry/gated_pair/return/spin.csv',import.meta.url),records.join('\n')+'\n')
console.log(records.slice(0,17).join('\n'))
