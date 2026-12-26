// Fresh bank of contact-trained teachers from NGI 13. Grading is external to the learner.
import assert from 'node:assert/strict'
import {orders,prepare,live,rules} from '../../NGI_09_20261225/six/six.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {P,free,avg,read,best,dwell,emit,rng,unit} from '../common.mjs'
import {startAngle,angle,mod,pattern,decode,dist,tolerance,hypotheses} from './receiver.mjs'
const bank=read('teachers.csv').trim().split('\n').slice(1).map(x=>x.split(',').map(Number))
assert.equal(bank.length,192)
function store(b,w){
 const az=angle(w),beta=Math.acos(Math.min(1,Math.hypot(...w)/.75))
 return [b,...[-1,1].map(z=>{const copy=P.copy(b);P.transform(copy,'turn',az+z*beta);return copy})]
}
function recall([b,c,d]){
 const a=P.angle(b),x=unit(P.angle(c)-a),y=unit(P.angle(d)-a)
 return x.map((v,i)=>.375*(v+y[i]))
}
function hold(cells){
 for(let t=0;t<4096;t++)for(const s of cells)free(s,'Z')
 assert(cells.every(s=>s.m===0))
 return recall(cells)
}
const rows=[],u=rng(6185102)
for(const [h,fav,dir,p0,p1,p2,tu,tv,k0,k1] of bank){
 const w=[tu,tv],p=[p0,p1,p2],known=[k0,k1]
 const weighted=q=>dwell(q).reduce((a,v,i)=>a+p[i]*v,0)
 for(const o of orders){
  const [a,b]=prepare(u()*2*Math.PI,54127+31*h+o.start)
  const header=live(a,b,rules.half,{...o,threshold:1e-8})
  const windows=pattern(w,startAngle(o),o.direction),heard=[]
  for(let n=0;n<360;n++){
    const enabled=windows.some(z=>mod((n+.5)/360-z.rise)<z.length)
    const {h,v}=b[0]
    link(a[0],b[0],enabled,'spring')
    free(a[1],'Z');free(b[1],'Z')
    const bit=Math.abs(springSignal(h,v,b[0].v,b[0].z))>1e-8
    assert.equal(bit,enabled);heard.push(bit)
  }
  const result=decode(header,heard)
  assert.equal(result.reason,'ok')
  assert(result.o.start===o.start&&result.o.direction===o.direction)
  const cells=store(b[0],result.w),immediate=recall(cells),held=hold(cells)
  const drift=dist(result.w,held),err=dist(held,w)
  assert(err<=tolerance&&drift<1e-10)
  const d=dwell(held)
  const runner=(fav+dir+3)%3,low=(fav-dir+3)%3
  rows.push({h,fav,dir,sector:o.start,sense:o.direction,header:header.join(' '),ticks:result.ticks.join(' '),
    fits:hypotheses(heard).length,error:err,drift,nowError:dist(w,immediate),u:held[0],v:held[1],
    actualWinner:best(dwell(w)),keptWinner:best(d),runnerRecognized:+(d[runner]>d[low]),
    wt:weighted(w),known:weighted(known),copied:weighted(held)})
 }
}
const result={cases:rows.length,uniqueTeachers:bank.length,headerTicks:960,transferTicks:360,freeTicks:4096,
 orientationCorrect:rows.length,withinTolerance:rows.length,unmarkedAtLeastThree:rows.filter(x=>x.fits>=3).length,
 unmarkedCounts:rows.reduce((r,x)=>{r[x.fits]=(r[x.fits]??0)+1;return r},{}),
 meanError:avg(rows.map(r=>r.error)),maxError:Math.max(...rows.map(r=>r.error)),maxDrift:Math.max(...rows.map(r=>r.drift)),
 favoriteCorrect:rows.filter(r=>r.keptWinner===r.fav).length,
 teacherFavorite:rows.filter(r=>r.actualWinner===r.fav).length,
 sameWinner:rows.filter(r=>r.actualWinner===r.keptWinner).length,
 runnerRecognized:rows.filter(r=>r.runnerRecognized).length,
 meanTeacher:avg(rows.map(r=>r.wt)),meanRegistered:avg(rows.map(r=>r.known)),meanCopy:avg(rows.map(r=>r.copied))}
emit('orientation/fresh.json',JSON.stringify(result,null,2)+'\n')
emit('orientation/fresh.csv',[Object.keys(rows[0]),...rows.map(r=>Object.values(r))].map(r=>r.join(',')).join('\n')+'\n')
console.log(result)
