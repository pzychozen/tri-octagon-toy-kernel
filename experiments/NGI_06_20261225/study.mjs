// Evaluator. No data, labels, tape or feasibility function in this module
// are imported by the receiver. The only replay arm is marked privileged.
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync,mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import {start,tick,recall,intersect,teach,finish,infer,propose,commit,angle,wrap,degree,
  input,observe,aspect} from './memory.mjs'
import {scale,rotate,rngFor,startRows,present,make} from '../NGI_05_20261225/continuous/receiver.mjs'
const bank05=JSON.parse(readFileSync(new URL('../NGI_05_20261225/continuous/results/design.json',import.meta.url))).bank
const pi=Math.PI, tol=1e-9, keys=[0,1,2,3]
const seed=7411406
const uniform=r=>2*r()-1
function fresh(){
  const rng=rngFor(seed), coin=()=>rng()<.5?-1:1
  return startRows(seed+1,64).map(row=>{
    const turn=uniform(rng)*pi,gap=coin()*(15+150*rng())*degree
    const axes=[...input,rotate(input[0],turn),rotate(input[0],turn+gap)]
    const x=+(rng()<.5),y=2+ +(rng()<.5)
    const lessons=[x,1-x,y,5-y].map(k=>({k,t:coin()*(.25+.4*rng())}))
    return {row,turn,gap,axes,lessons,bearing:uniform(rng)*pi}
  })
}
export function feasible(axes,target){
  const p=axes.map((u,i)=>Math.atan2(...scale(u,target[i]).reverse())).sort((x,y)=>x-y)
  return Math.max(...p.map((x,i)=>(p[i+1]??p[0]+2*pi)-x))>pi+1e-11
}
function measurements(s,axes){return axes.map(v=>observe(s,v))}
const signOK=(arr,labels)=>arr.every((x,i)=>x.response===labels[i])
const max=(xs)=>Math.max(...xs.map(Math.abs))
const gains=os=>os.map(o=>o.gain)
const delta=(a,b)=>a.map((x,i)=>x-b[i])
const diff=(a,b)=>max(delta(a,b))
const flatten=os=>os.flatMap(o=>o.powers)
const changed=(a,j)=>a.map((x,i)=>i===j?-x:x)
function queries(s,axes,labels,noise){
  const errors=[0,0]
  for(const i of keys)for(const h of [1,-1]){
    const v=scale(rotate(axes[i],noise[i*2+(h<0?1:0)]*degree),h*(h<0?.95:1.25))
    if(observe(s,v).response!==h*labels[i])errors[i>>1]++
  }
  return errors
}
const zero=Array(8).fill(0)
function oracle(old,axes){
  assert(old.every(x=>x.response!==0))
  const p=axes.slice(2).map((w,i)=>{
    const t=angle(w)+(old[2+i].response<0?pi:0)
    return [t-pi/2,t+pi/2]
  })
  return intersect(...p)
}
function summary(rows){
  const count=k=>rows.reduce((a,r)=>a+r[k],0)
  const worst=k=>Math.max(...rows.map(r=>r[k]))
  const group={n:rows.length}
  for(const k of ['feasible','boundary','lessonReject','preFail','tried','accepted','refused','hit','falseAccept',
    'refusedIntact','pair','allGains','signs','damaged','newDamage','editedSigns','deniedFeasible','safe5',
    'old1','later1','old5','later5','postQueryClean','secondN','secondPossible','secondAccept','secondSuccess',
    'secondDamage','secondIntact','firstChanged','secondChanged'])group[k]=count(k)
  const accepted=rows.filter(x=>x.accepted)
  const aspects=accepted.map(x=>x.ratio).sort((a,b)=>a-b)
  for(const k of ['ratio','powerError','rawError','pairError','laterMovement','extentDrift','waitDrift'])group['max_'+k]=worst(k)
  group.p95=aspects[Math.floor(.95*aspects.length)]??null
  group.holdWorst=Math.max(0,...accepted.map(x=>x.holdMotion))
  return group
}
const methods={
  bridge:{kind:'bridge'},fallback:{kind:'edges',fallback:true},basic9:{kind:'none',cap:9},
  numeric9:{kind:'numbers',cap:9},numeric9guard:{kind:'numbers',cap:9,guard:5*degree},
  numeric3both:{kind:'numbers',cap:3,both:true},numericWrite:{kind:'numbers',cap:9,write:1},
  numericTrain:{kind:'numbers',cap:9,train:1},numericFeedback:{kind:'numbers',cap:9,flip:.02},
  trainMargin:{kind:'edges',cap:9,train:1,guard:1.1*degree},
  twoAngles:{kind:'edges',cap:9,both:true,again:'other'},
  basic:{kind:'none'},collapsed:{kind:'all'},blocked:{kind:'edges',blocked:true},
  sign:{kind:'edges',sign:true},width:{kind:'width'},numbers:{kind:'numbers'},
  edges:{kind:'edges'},inferred:{kind:'edges',infer:true},shuffle:{kind:'edges',shuffle:true},
  cap3:{kind:'edges',cap:3},cap9:{kind:'edges',cap:9},guard:{kind:'edges',guard:5*degree},
  cap9guard:{kind:'edges',cap:9,guard:5*degree},
  flexible:{kind:'edges',both:true},flex3:{kind:'edges',both:true,cap:3},
  flex9:{kind:'edges',both:true,cap:9},flex9guard:{kind:'edges',both:true,cap:9,guard:5*degree},
  replay:{kind:'none',privileged:true},turnNoise:{kind:'edges',cap:9,write:1},
  secure:{kind:'edges',cap:9,write:1,secure:true},flexGuard:{kind:'edges',both:true,guard:5*degree},
  flex3guard:{kind:'edges',both:true,cap:3,guard:5*degree},cap3guard:{kind:'edges',cap:3,guard:5*degree},
  feedback:{kind:'edges',cap:9,flip:.02},trainFlag:{kind:'edges',cap:9,train:1},
  trainInfer:{kind:'edges',cap:9,train:1,infer:true,threshold:1.1*degree},
  trainExact:{kind:'edges',cap:9,train:1,infer:true},
  secondSame:{kind:'edges',cap:9,again:'same'},secondOther:{kind:'edges',cap:9,again:'other'},
  changedTwice:{kind:'edges',again:'other'},unflip:{kind:'edges',again:'same'}
}
const inside=startRows(seed+5,128)
export function designs(freshTest){
  const bank=freshTest?fresh():bank05
  const test=[]
  for(const [group,b] of bank.entries()){
    const histories=[]
    for(let code=0;code<16;code++){
      const labels=keys.map(k=>code>>k&1?-1:1)
      if(feasible(b.axes,labels))histories.push({code,labels})
    }
    assert.equal(histories.length,8)
    for(const {code,labels} of histories)for(const j of [0,1]){
      const requested=changed(labels,j)
      // Equal noise tapes across methods, both cue orders and both signs.
      const rng=rngFor(seed+8+test.length+10000*Number(freshTest))
      const noise=zero.map(()=>uniform(rng)), jitter=keys.map(()=>uniform(rng))
      const flags=keys.map(()=>rng()), err=uniform(rng)
      test.push({b,group,code,labels,j,requested,noise,jitter,flags,err,inside:inside[group+64*Number(freshTest)]})
    }
  }
  return test
}
function turn(s,j,set,m){
  if(m.blocked)return null
  if(m.sign){
    const p=propose(s,j,null)
    if(!p || Math.abs(wrap(p.normal-(set[0]+set[1])/2))>=(set[1]-set[0])/2-1e-10)return null
    return p
  }
  return propose(s,j,set,m)
}
function decision(s,j,m,message){
  if(m.privileged||m.shuffle)return turn(s,j,message,m)
  if(m.kind==='none'||m.fallback)return turn(s,j,null,m)
  if(m.kind==='all'){
    const center=angleFromResponse(observe(s,input[0]))
    return turn(s,j,[center-s.width,center+s.width],m)
  }
  const set=recall(s)
  const p=turn(s,j,set,m)
  if(!p||!m.secure)return p
  // Test both ends of the permitted turn error. For an invertible
  // orientation-preserving map an angle arc shorter than pi stays so.
  const t=angleFromResponse(observe(s,input[0]))+angle(s.T[0])+p.delta
  for(const delta of [-1,1]){
    const a=t+delta*m.write*degree
    const n=angle(p.T.map(([x,y])=>x*Math.cos(a)+y*Math.sin(a)))
    if(Math.abs(wrap(n-(set[0]+set[1])/2))>=(set[1]-set[0])/2-1e-10)return null
    for(const [i,u] of input.entries()){
      const sign=observe(s,u).response*(i===j?-1:1)
      if(sign*Math.cos(n-angle(u))<1e-10)return null
    }
  }
  return p
}
const angleFromResponse=o=>Math.atan2(o.i,o.r)
const feasibleResult=(os,changedSigns,target,j)=>signOK(os,changedSigns)&&
  diff(gains(os).slice(0,2),changed(target,j).slice(0,2))<tol

// Each request is a freshly prepared, continuously advancing physical trial.
// We never restore any previous face. The grader can record old values.
export function episode(d,m,message=null,trace=false){
  const {b,group,code,labels,j,requested,noise,jitter,flags,err}=d
  const {axes,row,lessons,bearing}=b
  const tr=trace?{group,code,j,axes,labels,requested,lessons:[]}:null
  const solo=['none','all'].includes(m.kind)
  const s=solo?make('arc',row,bearing):start(row,bearing,d.inside,.271+group,m.kind)
  let boundary=0,rejected=0,corrupt=0
  for(const [i,{k,t}] of lessons.entries()){
    const z=scale(rotate(axes[k],jitter[i]*(m.train||0)*degree),t)
    const o=observe(s,z), wrong=o.response!==labels[k]*Math.sign(t)
    const bad=flags[i]<(m.flip||0)
    corrupt+=+bad
    const flag=i<2?1:2
    if(m.infer&&infer(z,m.threshold)!==flag)boundary=1
    const result=solo?(present(s,z,o,wrong,false).reject?'conflict':'ok'):
      teach(s,z,wrong!==bad,m.infer?undefined:flag,m.threshold)
    if(result!=='ok')rejected++
    tick(s,1)
    if(i%2)tick(s,4096)
    if(trace)tr.lessons.push({z,wrong,corrupt:bad,result,response:o,stored:s.block?recall(s):null})
  }
  if(m.kind==='none')delete s.width
  const ready=solo||finish(s)
  if(ready&&m.kind==='edges')assert.deepEqual(Object.keys(s),['pair','inner','T','kind'])
  const old=measurements(s,axes),pre=gains(old),preFail=!signOK(old,labels)
  const fit=feasible(axes,requested)
  const two=!solo&&s.inner
  const oldSignal=ready&&!solo?recall(s):null
  const result={group,code,j,feasible:+fit,boundary,corrupt,lessonReject:+!!rejected,preFail:+preFail,
    tried:0,accepted:0,refused:0,hit:0,falseAccept:0,refusedIntact:0,pair:0,allGains:0,signs:0,damaged:0,newDamage:0,
    editedSigns:0,deniedFeasible:0,safe5:0,old1:0,later1:0,old5:0,later5:0,postQueryClean:0,
    ratio:0,r:0,q:0,branch:-1,powerError:0,rawError:0,pairError:0,laterMovement:0,extentDrift:0,waitDrift:0,holdMotion:0,
    secondN:0,secondPossible:0,secondAccept:0,secondSuccess:0,secondDamage:0,secondIntact:0,firstChanged:0,secondChanged:0}
  if(!m.flip&&!m.train)assert(ready&&!preFail&&!rejected)
  if(trace)Object.assign(tr,{old,oldSignal})
  // Never condition an action on the evaluator's old signs or feasibility.
  // A detected enrolment refusal is a public failure of the protocol.
  if(!ready||rejected)return {result,tr,oldSignal}
  result.tried=1
  // The one explicit replay control alone requests the old two directions.
  if(m.privileged)message=oracle(old,axes)
  // Assess the proposal during one live free step, then recompute using
  // current primary observations. No oscillator is used as a scratch copy.
  const preview=decision(s,j,m,message)
  tick(s,1)
  const waited=measurements(s,axes)
  const action=decision(s,j,m,message)
  if(!m.train&&!m.flip)assert.equal(!!preview,!!action)
  commit(s,action,err*(m.write||0)*degree)
  const instant=measurements(s,axes)
  tick(s,4096)
  const after=measurements(s,axes),post=gains(after),desired=changed(pre,j)
  const endSignal=two?recall(s):null
  const keep=signOK(after.slice(2),labels.slice(2))
  const maintained=after.slice(2).every((o,i)=>o.response===old[i+2].response)
  const gainErr=diff(post.slice(0,2),desired.slice(0,2))
  const pair=gainErr<tol
  const signs=signOK(after,requested)
  const clean=queries(s,axes,requested,zero)
  const e1=queries(s,axes,requested,noise),e5=queries(s,axes,requested,noise.map(x=>5*x))
  const unchanged=diff(pre,post)<tol&&maintained
  const ok=!!action&&!preFail&&signs&&pair&&clean.every(x=>x===0)
  // Certify the complete angular margin independently from the final
  // positive unit measurements at +/- 5 degrees (no learner access).
  const safe=signs&&[-5,5].every(g=>signOK(measurements(s,axes.map(u=>rotate(u,g*degree))),requested))
  if(ok)assert(fit)
  if(!action)assert(unchanged)
  const raw=after.map(o=>o.r),power=flatten(after)
  Object.assign(result,{accepted:+!!action,refused:+!action,hit:+ok,falseAccept:+(!!action&&!fit),
    refusedIntact:+(!action&&unchanged),pair:+(!!action&&pair),allGains:+(!!action&&diff(post,desired)<tol),
    signs:+signs,damaged:+!keep,newDamage:+!maintained,editedSigns:+(!!action&&keep&&!preFail&&signs),
    deniedFeasible:+(!action&&fit),safe5:+(ok&&safe),old1:e1[0],later1:e1[1],old5:e5[0],later5:e5[1],
    postQueryClean:+clean.every(x=>x===0),ratio:action?.aspect??0,r:action?.r??0,q:action?.q??0,branch:action?.branch??-1,
    powerError:action?diff(power.slice(3*(1-j),3*(2-j)),flatten(old).slice(3*(1-j),3*(2-j))):0,
    rawError:action?diff(raw.slice(0,2),changed(old.map(o=>o.r),j).slice(0,2)):0,pairError:action?gainErr:0,
    laterMovement:diff(pre.slice(2),post.slice(2)),extentDrift:endSignal?max(delta(endSignal,oldSignal).map(wrap)):0,
    waitDrift:diff(gains(waited),pre),holdMotion:diff(post,gains(instant))})
  if(trace)Object.assign(tr,{waited,action,instant,after,endSignal})
  if(action&&m.again){
    const idx=m.again==='same'?j:1-j
    const again=changed(requested,idx)
    result.secondN=1
    result.secondPossible=+feasible(axes,again)
    tick(s,1)
    const a2=decision(s,idx,m,null)
    commit(s,a2)
    tick(s,4096)
    const out=measurements(s,axes)
    result.secondAccept=+!!a2
    result.secondSuccess=+(!!a2&&feasibleResult(out,again,post,idx))
    result.secondDamage=+!signOK(out.slice(2),labels.slice(2))
    result.secondIntact=+(!a2&&diff(gains(out),post)<tol)
    result.firstChanged=+(diff(pre,post)>tol)
    result.secondChanged=+(!!a2&&diff(gains(out),post)>tol)
    if(trace)Object.assign(tr,{idx,again,a2,out})
  }
  return {result,tr,oldSignal}
}
export function study(testName,method,directory,n=1024){
  const m=methods[method]
  assert(m)
  const dir=join(resolve(directory),testName)
  mkdirSync(dir,{recursive:true})
  const ds=designs(testName==='fresh').slice(0,n)
  const tape=m.shuffle?JSON.parse(readFileSync(join(dir,'sensor.json'))):null
  // Seeded permutation, rejecting every pairing within a preparation.
  const indices=ds.map((_,i)=>i)
  if(m.shuffle){
    assert(n>=32)
    const rng=rngFor(seed+101+Number(testName==='fresh'))
    // Derange design blocks then independently shuffle their rows.
    const mix=a=>{for(let k=a.length-1;k>0;k--){
      const j=Math.floor((k+1)*rng());[a[k],a[j]]=[a[j],a[k]]
    }return a}
    const blocks=Array.from({length:ds.length/16},(_,i)=>i)
    do mix(blocks);while(blocks.some((b,i)=>b===i))
    for(const [g,b] of blocks.entries())indices.splice(g*16,16,...mix(indices.slice(0,16).map((_,i)=>16*b+i)))
    assert.equal(new Set(indices).size,ds.length)
    assert(indices.every((v,i)=>ds[v].group!==ds[i].group))
    writeFileSync(join(dir,'permutation.json'),JSON.stringify(indices)+'\n')
  }
  const rows=[],signals=[],examples={}
  for(const [i,d] of ds.entries()){
    const {result:r,tr,oldSignal}=episode(d,m,tape?.[indices[i]],true)
    rows.push(r);signals.push(oldSignal)
    if(tr)tr.grade=r
    for(const [name,match] of Object.entries({first:i===0,success:r.hit,adjust:r.hit&&r.r!==1,fail:r.feasible&&!r.hit,
      impossible:!r.feasible,damage:r.newDamage,second:r.secondSuccess&&r.r!==1,other:r.branch===1,secondDenied:r.secondPossible&&!r.secondAccept,
      enrollment:r.lessonReject||r.preFail,wrong:r.accepted&&!r.hit}))if(match&&!examples[name])examples[name]=tr
  }
  const fields=Object.keys(rows[0])
  const report=summary(rows)
  const save=(file,data)=>writeFileSync(join(dir,file),data)
  save(method+'.csv',[fields,...rows.map(x=>Object.values(x))].map(r=>r.join(',')).join('\n')+'\n')
  save(method+'.json',JSON.stringify({report,examples},null,1)+'\n')
  if(method==='edges')save('sensor.json',JSON.stringify(signals)+'\n')
  console.log(testName,method,report.n,report.feasible,report.accepted,report.hit,report.damaged,report.secondSuccess)
}
export {methods}
