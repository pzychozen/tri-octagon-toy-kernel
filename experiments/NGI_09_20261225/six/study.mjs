// Grader. Worlds, slips, orientation and truth remain outside read().
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {D,orders,prepare,live,read,wrap,rules,bound} from './six.mjs'
import {local} from '../../NGI_08_20261225/reader.mjs'
import {ack} from '../../NGI_08_20261225/link/radio.mjs'
const {abs,max}=Math
const groups={},examples={},events=[],cache=new Map()
const grant={n:0,good:0,missed:0,substituteYes:0,silenceYes:0}
const first=orders.filter(z=>z.start<3)
function trial(name,key,phase,config){
 const {start,direction,aligned=false,slip=0}=config
 const type=key+'_'+name
 const seed=98707+Math.round((phase+180)*20)+start
 if(!cache.has(seed))cache.set(seed,prepare(phase*D,seed))
 const [a,b]=structuredClone(cache.get(seed))
 const before=[local(a),local(b)]
 assert(abs(wrap(before[0]-phase*D))<1e-10)
 const counts=live(a,b,rules[key],config)
 const x=read(counts,rules[key],aligned)
 const drift=max(abs(wrap(local(a)-before[0]-slip)),abs(wrap(local(b)-before[1])))
 assert(drift<1e-10)
 const s=groups[type]??={name,key,n:0,correct:0,refused:0,ambiguous:0,wrong:0,badSlot:0,badSpin:0,badPhase:0,stale:0,maxDegrees:0,maxLocalDrift:0}
 s.n++
 s.maxLocalDrift=max(s.maxLocalDrift,drift)
 const err=x.w!==null?abs(wrap(x.w-phase*D)):null
 const bad=x.start!==start||x.direction!==direction||err>bound
 const result=x.w===null?'refused':bad?'wrong':'correct'
 s[result]++
 if(x.reason==='ambiguous')s.ambiguous++
 if(x.w!==null){
  s.badSlot+=+(x.start!==start)
  s.badSpin+=+(x.direction!==direction)
  s.badPhase+=+(err>bound)
  s.stale+=+(abs(wrap(x.w-phase*D-slip))>bound)
  s.maxDegrees=max(s.maxDegrees,err/D)
 }
 events.push([type,phase,start,direction,config.period??150,config.switchTo?.start??'',config.switchTo?.direction??'',counts.join(' '),
   x.start,x.direction,x.w===null?'':x.w/D,x.period??'',x.reason,result])
 const rec=examples[type]??={}
 rec[result]??={phase,config,counts,x}
 // Independent, previously aligned 25-update permission slot. The decision
 // and actual source content do not enter this control. The channel here
 // physically transmits NO and the imposed replacement is post-detection.
 if(name==='base'&&key==='half'){
    const no=ack(a,b,false),yes=ack(a,b,true)
    const falseGrant=ack(a,b,false,{replace:[21]})
    const blocked=ack(a,b,true,{blocked:true})
    grant.n++
    grant.good+=+(yes.word===1&&no.word===0)
    grant.missed+=+(yes.word!==1)
    grant.substituteYes+=+(falseGrant.word===1)
    grant.silenceYes+=+(blocked.word===1)
 }
}
const jobs=process.argv.slice(2)
for(const key of jobs.length?jobs:Object.keys(rules)){
 for(let p=-180;p<180;p+=3)for(const order of orders)trial('base',key,p,order)
 if(key!=='plain'){
  for(let p=-180;p<180;p+=6)for(const order of first){
   trial('aligned',key,p,{...order,aligned:true})
   for(const next of first)if(order!==next)trial('rewired',key,p,{...order,aligned:true,switchTo:next})
  }
 }
 if(['half','reference'].includes(key)){
  for(let p=-180;p<180;p+=7.5)for(const order of orders){
    const doTest=(name,args)=>trial(name,key,p,{...order,...args})
    doTest('slow',{period:157.5,delay:9.17})
    doTest('fast',{period:142.5,delay:1.36})
    doTest('drift',{drift:.05})
    doTest('switched',{shift:1})
    doTest('disturbed',{slip:20*D})
    doTest('weak',{level:1e-15})
    doTest('absent',{loss:1})
    doTest('noise',{noise:.0001,threshold:.0002,common:.987})
  }
 }
 console.log('Completed',key)
}
for(const r of Object.values(groups)){
 assert.equal(r.correct+r.refused+r.wrong,r.n)
 if(['half','reference'].includes(r.key)&&['base','fast','slow','aligned'].includes(r.name))assert.equal(r.correct,r.n)
 if(['absent','weak'].includes(r.name))assert.equal(r.refused,r.n)
 if(r.key==='plain')assert.equal(r.refused,r.n)
}
console.table(Object.values(groups).map(({name,key,n,correct,refused,ambiguous,wrong,badSlot,badSpin,badPhase,stale})=>({name,key,n,correct,refused,ambiguous,wrong,badSlot,badSpin,badPhase,stale})))
const tag=jobs.length?jobs.join('-'):'study'
console.log(grant)
writeFileSync(tag+'.csv',['group,phase,start,direction,period,nextStart,nextSpin,counts,guess,spin,decoded,T,reason,result',...events.map(z=>z.join(','))].join('\n')+'\n')
writeFileSync(tag+'.json',JSON.stringify({bound:bound/D,groups,examples,grant},null,2)+'\n')
