import {read,tape,run,rules,simulate} from './observer.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const dir=process.argv[2],save=process.argv.includes('--write')
const output=(file,data)=>{
 const url=new URL(file,import.meta.url)
 if(save)writeFileSync(url,data)
 else assert.equal(readFileSync(url,'utf8').replaceAll('\r','')===data,true,file)
}
const reference=read(dir,24)
function audit(A,seed,opt){
 const T=tape(A,A,seed,opt)
 for(const rule of ['always','hold']){
   const log=[],test=run(T,rule,log).all
   const {last,paths,frames}=simulate(A.series,{...T.p,flip:rule==='always'?'local':'off'})
   assert.deepEqual([test.sent,test.heard,test.ownYes,test.flips,test.meeting],
     [last.arrived,last.arrived-last.blocked,last.received,last.flips,last.meet])
   assert.equal(paths.length,log.length)
   for(const [t,side,j,result,meeting,sign,flip] of log){
      const f=frames[t]
      assert.equal(sign,f.out.spin>0?1:0)
      assert.equal(result,f.inReach?+(f.verdict==='received'):-1)
      assert.equal(meeting,+f.meeting);assert.equal(flip,+f.flip)
   }
 }
 // Changing all later comparator outcomes must leave the prefix identical.
 for(const rule of ['learn','learnFrozen']){
    const log=[],check=[]
    run(T,rule,log)
    run({...T,frames:T.frames.map((f,t)=>t<1000?f:{...f,match:+!f.match})},rule,check)
    assert.deepEqual(log.filter(x=>x[0]<1000),check.filter(x=>x[0]<1000))
 }
}
const main={delay:15,origin:30,reader:'relative',mixed:false}
const conditions={base:main,zero:{...main,origin:0},short:{...main,delay:5},long:{...main,delay:31},
 parity:{...main,reader:'parity'},bearing:{...main,reader:'bearing'},
 mixed:{...main,mixed:true},mixedParity:{...main,mixed:true,reader:'parity'},mixedBearing:{...main,mixed:true,reader:'bearing'}}
const fixed=['hold','always','ifYes','ifNo','positive']
const earnings=new Map([...fixed,...Array.from({length:16},(_,i)=>i)].map(k=>[k,0]))
for(let seed=3100;seed<3132;seed+=2){
 const A=read(dir,seed),T=tape(A,A,seed,main)
 for(const rule of earnings.keys()){
   // One rehearsal per rule. All calibration messages are genuine.
   const score=run(T,rule).all
   earnings.set(rule,earnings.get(rule)+score.ownYes+score.falseYes)
 }
}
function best(arms){
 return arms.reduce((a,b)=>earnings.get(a)>=earnings.get(b)?a:b)
}
const fit={fitTable:best([...earnings.keys()].filter(k=>typeof k==='number')),
 fitSide:best([0,3,12,15]),fitFixed:best(fixed)}
console.log('Frozen rules',fit)
output('calibration.csv','rule,accepted\n'+[...earnings.entries()].map(a=>a.join(',')).join('\n')+'\n')
const rows=[],events=[],snap=[]
const keys=Object.keys(run(tape(reference,reference,24,main),'hold').all)
rows.push(['seed','condition','rule','window',...keys].join(','))
events.push('condition,rule,tick,upper,gap,incoming,meeting,positive,flip,matches,heard')
snap.push('seed,condition,cell,decisions,successes')
let audits=0
for(const seed of [24,...Array.from({length:96},(_,i)=>4100+i*2)]){
 const A=seed===24?reference:read(dir,seed),B=read(dir,seed===24?3101:seed+1)
 for(const [key,opt] of Object.entries(conditions)){
   if(!opt.mixed&&(seed===24||seed===4100||seed===4290)){audit(A,seed,opt);audits+=2}
   const T=tape(A,B,seed,opt)
   let sent=null
   for(const name of rules.concat(Object.keys(fit))){
     const log=seed===24&&['base','zero'].includes(key)&&['hold','always','blind','learn','ifYes','ifNo','fitTable','fitSide'].includes(name)?[]:null
     const arm=fit[name]??name
     const r=run(T,arm,log)
     if(sent===null)sent=r.all.sent
     assert.equal(sent,r.all.sent)
     assert.equal(r.all.sent,r.all.own+r.all.foreign)
     assert(r.all.heard>=r.all.ownYes+r.all.falseYes)
     if(log)for(const line of log)events.push([key,name,...line].join(','))
     for(const window of ['all','late','after256'])rows.push([seed,key,name,window,...keys.map(k=>r[window][k])].join(','))
     if(name==='learn')for(let i=0;i<8;i++)snap.push([seed,key,i,r.N[i],r.W[i]].join(','))
   }
 }
}
output('histories.csv',rows.join('\n')+'\n')
output('example.csv',events.join('\n')+'\n')
output('credits.csv',snap.join('\n')+'\n')
console.log('Matched',audits,'original replays. Passed prefix tests.',rows.length-1,'aggregate rows.')
