// NGI 13 orientation test. Run from this folder with the sibling studies intact.
// Labels and expected coefficients stay outside receiver.mjs.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {live,prepare,orders,rules,wrap,bound} from '../../NGI_09_20261225/six/six.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {clock} from '../../NGI_12_20261226/timing.mjs'
import {count,T,rot,mod,valid,angle,dist,startAngle,pattern,windows,ids,decode,hypotheses,segment,tolerance,endpointBound} from './receiver.mjs'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','')
const {abs,PI,hypot}=Math,deg=PI/180,turn=2*PI
const bank=read('../../NGI_12_20261226/resize.csv').trim().split('\n').slice(1).map(r=>r.split(',')).filter(r=>r[0]==='time').map(r=>r.slice(4,6).map(Number))
assert.equal(bank.length,512)
const phase=clock().phase
const campaign=[
 ['clean',{}],['controlPlain',{kind:'plain'}],['headerSlow',{period:157.5,delay:9.17}],
 ['headerFast',{period:142.5,delay:1.36}],['headerDrift',{drift:.05}],
 ['headerMissing',{loss:1}],['headerSlip',{shift:1}],['dataMissing',{missing:true}],
 ['dataDrift',{warp:.05}],['phaseShift5',{offset:5}],['phaseShift60',{offset:60}],
 ['phaseShift120',{offset:120}],['reversed',{reverse:true}],
 ['markedClean',{mark:true}],['markedShift120',{mark:true,offset:120}],
 ['markedReversed',{mark:true,reverse:true}],['markedHeaderDrift',{mark:true,drift:.05}],
 ['markedWrongReceiver',{mark:true,local:120}]
]
const ticks=960+count
const summary={},examples=[],rows=[]
let checked=0,reads=0,mismatch=0,wrapped=0,symmetryChecks=0,maxSymmetryError=0
const winner=w=>{const list=windows.map(({a,b})=>T(b,w)-T(a,w));return list.indexOf(Math.max(...list))}
function trial(name,config,i,j){
 const o=orders[j],k=i%3
 // Keep the three target positions represented. Starting sectors and directions
 // are balanced within every preparation. Preamble phase unrelated to the preference.
 const w=rot(bank[i],k*turn/3),phi=config.mark?angle(w):wrap(i*2.399963229728653-.37)
 const [a,b]=prepare(phi,193123+i*29+j)
 const kind=config.kind??'half'
 const header=live(a,b,rules[kind],{...o,period:config.period,delay:config.delay,drift:config.drift,shift:config.shift,loss:config.loss,threshold:1e-8})
 const d=config.reverse?-o.direction:o.direction,alpha=startAngle(o)+(config.offset||0)*deg
 const arc=pattern(w,alpha,d),heard=[],sent=[]
 for(let t=0;t<count;t++){
   const x=(t+.5)/count,f=x+(config.warp||0)*x*(1-x)
   const mask=arc.filter(q=>mod(f-q.rise)<q.length)
   assert(mask.length<2)
   if(i<3){
     const theta=phase(mod(T(alpha,w)+d*f),w)
     for(const [m,id] of ids.entries()){
       assert.equal(valid(theta,id),mask.some(q=>q.i===m))
       checked++
     }
   }
   const on=!!mask.length&&!(config.missing&&mask[0].i===1)
   const h=b[0].h,v=b[0].v
   link(a[0],b[0],on,'spring')
   free(a[1],'Z');free(b[1],'Z')
   const bit=abs(springSignal(h,v,b[0].v,b[0].z))>1e-8
   reads++;mismatch+=+(on!==bit)
   heard.push(bit);sent.push(+on)
 }
 for(const q of [...a,...b])assert.equal(q.m,0)
 const result=decode(header,heard,kind,!!config.mark)
 const {reason,o:pred}=result
 const headerOK=pred.start===o.start&&pred.direction===o.direction
 const released=reason==='ok'
 const deployed=released?rot(result.w,(config.local||0)*deg):null
 const error=deployed?dist(w,deployed):null
 const q=summary[name]??={n:0,orientationCorrect:0,orientationWrong:0,headerPhaseMiss:0,accepted:0,inTolerance:0,wrong:0,refused:0,wrongFavorite:0,meanError:0,maxError:0,matchedFavorite:0,assume0:0,reasons:{}}
 q.n++
 q.orientationCorrect+=+headerOK
 q.orientationWrong+=+(pred.w!==null&&!headerOK)
 q.headerPhaseMiss+=+(pred.w!==null&&abs(wrap(phi-pred.w))>bound)
 q.accepted+=+released
 q.refused+=+!released
 q.reasons[reason]=(q.reasons[reason]||0)+1
 if(released){
   q.meanError+=error
   q.maxError=Math.max(q.maxError,error)
   q.inTolerance+=+(error<=tolerance)
   q.wrong+=+(error>tolerance)
   q.matchedFavorite+=+(winner(deployed)===winner(w))
   q.wrongFavorite+=+(winner(deployed)!==winner(w))
 }
 let candidates=''
 if(name==='clean'){
   const hypothesesList=hypotheses(heard)
   candidates=hypothesesList.length
   assert(candidates>=3)
   const half=segment(heard)
   wrapped+=+(heard[0]&&heard.at(-1))
   // With no preamble, assume the first rising edge belongs to O3.
   const v0=half.map(r=>r.n); q.assume0+=+(v0.indexOf(Math.max(...v0))===winner(w))
   for(const n of [1,2]){
      const p=pattern(rot(w,n*turn/3),alpha+n*turn/3,d)
      for(let m=0;m<3;m++){
        maxSymmetryError=Math.max(maxSymmetryError,abs(p[m].rise-arc[m].rise),abs(p[m].length-arc[m].length))
      }
      assert.deepEqual(sent,Array.from({length:count},(_,t)=>+p.some(v=>mod((t+.5)/count-v.rise)<v.length)))
      symmetryChecks++
   }
   assert(released&&headerOK&&error<=tolerance)
 }
 const record={case:name,preparation:i,start:o.start,direction:o.direction,header:header.join(' '),lengths:segment(heard).map(p=>p.n).join(' '),inferredStart:pred.start,inferredDirection:pred.direction,reason,candidates,headerErrorDeg:pred.w===null?'':abs(wrap(pred.w-phi))/deg,error:error??'',favorite:winner(w),chosen:deployed?winner(deployed):''}
 rows.push(record)
 if(i===0&&(j===0||j===1||j===8))examples.push({...record,w,estimated:result.w,deployed,counts:result.ticks,residual:result.residual})
}
for(const [name,c] of campaign){
 for(let i=0;i<(name==='clean'?512:24);i++)for(let j=0;j<12;j++)trial(name,c,i,j)
 const q=summary[name]
 q.meanError=q.accepted?q.meanError/q.accepted:null
 console.log(name,q.n,q.orientationCorrect,q.inTolerance,q.refused,q.wrong,q.wrongFavorite)
}
assert.equal(mismatch,0)
assert.equal(summary.clean.wrongFavorite,0)
assert.equal(summary.headerMissing.accepted,0)
assert.equal(summary.dataMissing.accepted,0)
assert.equal(summary.controlPlain.accepted,0)
const plausible=rows.filter(r=>r.case==='clean').reduce((s,r)=>{s[r.candidates]=(s[r.candidates]||0)+1;return s},{})
const results={ticks,tolerance,endpointBound,windows,checked,wrapped,reads,mismatch,symmetryChecks,maxSymmetryError,plausible,summary,examples}
const output={'results.json':JSON.stringify(results,null,2)+'\n','trials.csv':[Object.keys(rows[0]).join(','),...rows.map(row=>Object.values(row).join(','))].join('\n')+'\n'}
for(const [file,data] of Object.entries(output)){
 if(process.env.ORIENT13_SAVE==='1')writeFileSync(new URL(file,import.meta.url),data)
 else assert.equal(data===read(file),true,file)
}
console.log('Sensor mismatches',mismatch,'reads',reads,'clean boundary splits',wrapped,'data-only fits',plausible)
