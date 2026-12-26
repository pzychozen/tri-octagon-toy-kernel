// Preregistered blend (choose.mjs) vs full proportional rule. The evaluator
// scores nominal and true ±5° margins, and reports incomplete assumptions.
import {designs} from '../../NGI_06_20261225/study.mjs'
import {cases,axes,D,H,edit,wrap,signedArc,margin,recover,gains,summarize} from './angles.mjs'
import {writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const {abs,round,sqrt,cos,sin,max,min,atan2,PI}=Math
const save=(name,x)=>writeFileSync(name,JSON.stringify(x,null,2)+'\n')
const frozen=JSON.parse(readFileSync('frozen.json'))
const f=frozen.chosen
assert(f===.5)
const errors={},measurements=[],clean=[]
const closest=(x,step)=>step?round(x/step)*step:x
const g=5*D

function grade(bank,F,rows,bm,bk,mode){
  const dm=bm?2*PI/2**bm:0,dk=bk?H/(2**bk-1):0
  const out={bank,F,bm,bk,mode,n:rows.length,refusedSensor:0,refusedPlan:0,accepted:0,
    lost:0,marginFail:0,strict:0,safe:0,wrongSector:0,worstCenterDeg:0,
    weakestWriteDeg:90,maxGainError:0}
  for(const {m,B,A,j,group,code} of rows){
    // Frozen 05 gain observation and raw map servo. Only the two local
    // measurements entering the decoder are quantized in the first two modes.
    const q=closest(m,dm),k=closest(B.h,dk)
    const Bhat=mode==='safe'?recover(q,k,F,dm/2,dk/2):recover(q,k,F)
    if(!Bhat){out.refusedSensor++;continue}
    out.wrongSector+=+(margin(A,q)<=1e-12)
    out.worstCenterDeg=max(out.worstCenterDeg,abs(wrap(Bhat.p-B.p))/D)
    if(mode==='safe')assert(margin(B,Bhat.p)>=Bhat.h-1e-10)
    const cand=edit(m,Bhat,j,9,g)
    if(!cand){out.refusedPlan++;continue}
    const [a,b]=gains(m,axes).map((x,i)=>i===j?-x:x)
    const {r}=cand
    // Additional counterfactual. Apply the map using the rounded outer
    // orientation instead of the untouched local orientation. Primary gains
    // supplied to planning remain exact, to isolate the effect of this error.
    const d=mode==='roundedWrite'?wrap(m-q):0
    const x=a*cos(d)+(b-a/2)/sqrt(.75)*sin(d)
    const y=b*cos(d)+(b/2-a)/sqrt(.75)*sin(d)
    const e=max(abs(x-a),abs(y-b))
    const n=atan2((-.5*x*r-y)/sqrt(.75),x*r)
    const slack=min(margin(B,n),margin(signedArc(axes,[a,b]),n))
    out.accepted++
    out.lost+=+(slack<=0)
    out.marginFail+=+(slack<g-1e-10)
    out.strict+=+(slack>0&&e<1e-9)
    out.safe+=+(slack>=g-1e-10&&e<1e-9)
    out.weakestWriteDeg=min(out.weakestWriteDeg,slack/D)
    out.maxGainError=max(out.maxGainError,e)
    if(slack<g-1e-10||e>=1e-9){
      const what=slack<=0?'sign':slack<g-1e-10?'margin':'gain'
      const key=[bank,F,bm,bk,mode,what].join('_')
      errors[key]??={group,code,j,m,q,k,B,Bhat,cand,n,e,slack}
    }
  }
  if(!out.accepted)out.weakestWriteDeg=null
  if(mode==='safe')assert.equal(out.safe,out.accepted)
  assert.equal(out.n,out.refusedSensor+out.refusedPlan+out.accepted)
  measurements.push(out)
}
for(const [bank,ds] of [['development',designs(false)],['fresh',designs(true)]]){
  for(const F of [f,1]){
    const rows=cases(ds,F),stat=summarize(ds,F)
    if(bank==='development')assert.deepEqual(stat,frozen.fit.find(r=>r.f===F))
    clean.push({bank,...stat})
    for(const bits of [4,6,8,10,12,14,16,20,24,32,36]){
      for(const [bm,bk] of [[bits,bits],[0,bits],[bits,0]]){
        for(const mode of bm?['nearest','safe','roundedWrite']:['nearest','safe']){
          grade(bank,F,rows,bm,bk,mode)
        }
      }
    }
  }
}
save('clean.json',clean)
save('first-errors.json',errors)
writeFileSync('precision.csv',[Object.keys(measurements[0]),...measurements.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n')
console.table(clean)
console.table(measurements.filter(r=>r.bm===r.bk&&r.F===f&&r.bm<=12)
 .map(({bank,bm,mode,accepted,lost,marginFail,strict,safe})=>({bank,bm,mode,accepted,lost,marginFail,strict,safe})))
