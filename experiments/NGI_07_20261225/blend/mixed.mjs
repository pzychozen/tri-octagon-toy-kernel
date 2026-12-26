import {cases,axes,wrap,D,margin,signedArc} from './angles.mjs'
import {localVector,update,project,dot} from './reflect.mjs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
const {max,min,abs,atan2,PI,cos,sin,round}=Math
function simulate(rows,wbits,gbits,bank){
  let requests=0,first=0,accepted=0,strict=0,guarded=0,worst=0,drift=0,worstBearing=0,maxAspect=0
  for(const {m,B,j} of rows){
    const C=[cos(m),sin(m)]
    let T=[[1,0],[0,1]]
    const widthStep=wbits?PI/2/(2**wbits-1):0
    const gainStep=gbits?2/(2**gbits-1):0
    const k=widthStep?round(B.h/widthStep)*widthStep:B.h
    const g0=project(T,C)
    // Mixed requests. No restore or undo history even when denied.
    for(const [n,idx] of [j,1-j,j,1-j,1-j,j,j,1-j].entries()){
      requests++
      const real=project(T,C)
      const measured=real.map(x=>gainStep?round((1+x)/gainStep)*gainStep-1:x)
      const [x,y]=localVector(T,measured)
      worstBearing=max(worstBearing,abs(wrap(m-atan2(y,x))))
      const next=update(T,measured,idx,k,widthStep/2,.5,Math.asin(gainStep))
      if(!next)continue
      T=next
      accepted++
      if(!n)first++
      const g=project(T,C)
      const err=max(...g.map((x,i)=>abs(x-real[i]*(i===idx?-1:1))))
      const a=aspect(T)
      maxAspect=max(a,maxAspect)
      assert(a<=9+1e-8)
      worst=max(worst,err)
      drift=max(drift,...g.map((x,i)=>abs(abs(x)-abs(g0[i]))))
      const normal=T.map(w=>dot(w,C))
      const direction=atan2(normal[1],normal[0])
      const desired=real.map((x,i)=>i===idx?-x:x)
      const guard=min(margin(B,direction),margin(signedArc(axes,desired),direction))
      if(guard>=5*D-1e-10){guarded++;if(err<1e-9)strict++}
    }
  }
  assert.equal(guarded,accepted)
  assert(worst<=(gbits?4/(2**gbits-1):0)+1e-13)
  assert(drift<=(gbits?32/(2**gbits-1):0)+1e-13)
  if(!gbits||gbits>=35){assert.equal(strict,accepted);assert(drift<1e-9)}
  return {bank,wbits,gbits,requests,first,accepted,strict,guarded,worst,drift,worstBearing,maxAspect}
}
const stats=[]
for(const [name,ds] of [['original',designs(false)],['fresh',designs(true)]]){
  const rows=cases(ds,.5)
  for(const wbits of [0,8,12])for(const gbits of [0,12,24,32,35,36])
    stats.push(simulate(rows,wbits,gbits,name))
}
writeFileSync('mixed.json',JSON.stringify(stats,null,2)+'\n')
console.table(stats.filter(x=>!x.gbits||x.wbits===8).map(({bank,wbits,gbits,first,accepted,strict,worst,drift})=>({bank,wbits,gbits,first,accepted,strict,worst,drift})))
