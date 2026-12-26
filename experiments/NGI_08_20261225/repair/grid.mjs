// First-angle audit of all admissible first writes. Every replay starts
// independently. No injected truth enters a call to audit().
import {trials,D,wrap} from './trials.mjs'
import {audit,centerMap} from './guard.mjs'
import {rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {estimate,plan,rel} from './api.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const {PI,cos,sin,abs,sqrt,hypot,sign,max,min}=Math
const save=(k,x)=>writeFileSync(k+'.json',JSON.stringify(x,null,2)+'\n')
const all=[],first={},data=[]
for(const fresh of [false,true]){
 const bank=fresh?'fresh':'original', cases=[...trials(fresh)]
 for(const mode of ['default','center','geometric']){
  const S={},config={mode}
  const summaries={bank,mode,N:cases.length,maxAspect:0,maxRatio:0,allWidths:0,seenWidth:0,okWidth:0,altEmergency:0,worstError:0,minSeparation:Infinity}
  function test(key,mNow,T,msg,m,n){
   const c=S[key]??={n:0,clear:0,repair:0,reject:0,ambiguous:0,even:0,right:0,falseMove:0,missed:0}
   const a=audit(mNow,T,msg,config)
   c.n++;c[a.state]++
   const err=abs(wrap(mNow-(a.state==='repair'?a.delta:0)-m))
   if(a.delta!==null){
    if(err<1e-8)c.right++
    else if(a.state==='repair')c.falseMove++
    else c.missed++
   }
   const id=[bank,mode,key].join('_')
   if(!first[id]&&(a.state==='ambiguous'||a.delta!==null&&err>=1e-8))first[id]={n,m,mNow,T,msg,a}
   return a
  }
  for(const {m,T:src,message:msg,fault,n,d,o} of cases){
   const T=mode==='default'?src:centerMap(m,msg.j,src,config)
   const asp=aspect(T)
   assert(asp<=9+1e-8)
   summaries.maxAspect=max(summaries.maxAspect,asp)
   const invert={j:msg.j,tag:-msg.tag},plus={j:msg.j+1,tag:msg.tag},minus={j:msg.j-1,tag:msg.tag}
   const before=m+fault
   const identity=[[1,0],[0,1]],broken=T.map(col=>rotate(col,D))
   test('before',m,identity,msg,m,n)
   test('beforeInverted',m,identity,invert,m,n)
   test('beforeWrongWidth',m,identity,plus,m,n)
   test('clean',m,T,msg,m,n)
   const normal=test('outer',before,T,msg,m,n)
   if(normal.delta!==null)summaries.worstError=max(summaries.worstError,abs(wrap(normal.delta-fault)))
   test('invert',m,T,invert,m,n)
   test('outerInvert',before,T,invert,m,n)
   test('plus',m,T,plus,m,n)
   test('minus',m,T,minus,m,n)
   test('outerPlus',before,T,plus,m,n)
   test('outerMinus',before,T,minus,m,n)
   test('outerPlusInvert',before,T,{j:plus.j,tag:invert.tag},m,n)
   test('mapRot1',m,broken,msg,m,n)
   test('mapRot1Outer',before,broken,msg,m,n)
   test('mapMultiply',m,T.map(col=>col.map(x=>x*1.01)),msg,m,n)
   test('mapElement',m,[T[0],[T[1][0]+.01,T[1][1]]],msg,m,n)
   test('angle90',m+PI/2,T,msg,m,n)
   test('angle180',m+PI,T,msg,m,n)
   test('angle120',m+2*PI/3,T,msg,m,n)
   test('angle120Invert',m+2*PI/3,T,invert,m,n)
   test('angle150',m+5*PI/6,T,msg,m,n)
   const alt=estimate(before,T,invert.tag)
   const reverse=plan({pair:o.pair,T},msg,d.j,Infinity,0)
   assert(reverse)
   test('even',m,reverse,msg,m,n)
   test('evenSlip',before,reverse,msg,m,n)
   const p=Math.atan2(T[0][1],T[0][0]),r=hypot(...T[0])**2
   summaries.maxRatio=max(summaries.maxRatio,max(r,1/r))
   const other=centerMap(m+PI/2,msg.j,T,config)
   if(other!==null)summaries.minSeparation=min(summaries.minSeparation,abs(Math.log(hypot(...other[0])**2/r)))
   if(mode!=='geometric'){
    let agree=0,altmatch=0
    for(let j=1;j<=254;j++)if(j!==msg.j){
      const a=audit(before,T,{j,tag:msg.tag},config)
      summaries.allWidths++
      if(a.delta===null)summaries.seenWidth++
      else agree++
      if(a.roots.length===1&&a.roots[0].tag!==msg.tag){
        altmatch++
        if(!first['wrongWord'+mode])first['wrongWord'+mode]={bank,n,m,before,T,msg,word:{j,tag:-msg.tag},roots:a.roots}
      }
    }
    summaries.okWidth+=agree;summaries.altEmergency+=altmatch
   }
   data.push([bank,mode,n,d.group,d.code,d.j,m,msg.j,msg.tag,fault,r,asp,normal.state,normal.delta,alt])
  }
  summaries.diagnostics=S
  all.push(summaries)
  console.log(bank,mode,S.outer.repair,S.outerInvert.falseMove,S.plus.reject,S.mapRot1.falseMove,S.mapRot1Outer.falseMove,summaries.maxAspect,summaries.minSeparation,summaries.altEmergency)
  assert.equal(S.clean.clear,cases.length)
  assert.equal(S.outerInvert.repair,0)
  assert.equal(S.before.repair,0)
  assert.equal(S.evenSlip.repair,0)
 }
}
save('grid',all)
save('first',first)
writeFileSync('grid.csv',['bank,mode,n,group,code,index,m,bin,tag,slip,ratio,aspect,decision,estimated,legacyInverted',...data.map(a=>a.join(','))].join('\n')+'\n')
