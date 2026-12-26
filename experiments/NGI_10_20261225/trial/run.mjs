// Only the grader sees fork type, travel conditions and the scalar comparator.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {gzipSync} from 'node:zlib'
import {Worker,isMainThread,workerData,parentPort} from 'node:worker_threads'
import {once} from 'node:events'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {make,teach,observe,local,propose,payload,advanceAll,wrap,D} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {rngFor,scale,rotate,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {machine,readOuter,encodeOuter,readInner,encodeInner} from './register.mjs'
const {PI,min,max,abs,sign,round,floor}=Math
const M=32,parts=3
const options={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
const scoreFace=()=>({x:0,n:0,j:0,votes:0})
function numerical(state,a) {
  const {x,j,n}=state
  const ask=j?j===1:abs(x)<=.32+1e-12||n>=2
  function act(cue) {
    const r=ask?cue:a*(j?-sign(x):x>=0?1:-1)
    function seen(y){
      const b=a*r*(2*y-1)
      if(j){
        state.votes+=+(b*x<0)
        if(j===4||!state.votes){
          if(state.votes>=3)state.x=-x
          state.votes=state.j=0
        }else state.j++
        return
      }
      state.n=abs(y-(1+x*a*r)/2)>.60+1e-12?n+1:0
      state.x=(x*7+b)/8
      if(state.n===4) {
        // Recover by walking the four affine steps backwards.
        for(let i=0;i<4;i++)state.x=(8*state.x-b)/7
        state.n=0;state.j=1
      }
    }
    return {r,seen}
  }
  return {ask,act}
}
function bank(h,world) {
  const u=rngFor(438816+h*917)
  const cut=23+floor(u()*8),length=cut+19+floor(u()*9),events=[]
  const checkRate=h%2?.70:.95
  const init=[h%4<2?1:-1,(h%8<4?1:-1)]
  for(let t=0;t<length;t++){
    const first=+(u()<.5)
    for(const k of [first,1-first]){
      const a=u()<.5?1:-1,coin=u(),flip=u(),ins=u(),side=u()<.5?1:-1
      const b=k===1&&world!=='both',i=t-cut
      // Engineered common exposure. The diagnostic stresses a rare state.
      const training=!b&&i<0,early=!b&&i>=0&&i<4
      const change=world!=='constant'&&!b&&(early||i>=4&&['lasting','both','badGrant','oneOfThree','twoOfThree'].includes(world))
      const outage=world==='outage'&&!b&&i>=4&&i<12
      const tie=outage||(!training&&!early&&coin<.2)
      const road=a*init[k]*(change?-1:1)*(training||early||flip<.95?1:-1)
      const cue=tie?side:road*(ins<checkRate?1:-1)
      const arrives=r=>+(tie?!outage&&coin<.1:road===r)
      events.push({k,t,a,cue,arrives,tie,road})
    }
  }
  return {cut,events,checkRate}
}
function run(h,world,d,id){
  const {b,j,labels}=d,axes=b.axes
  const s=make([b.row,b.bearing,d.inside,.271+d.group])
  for(const [i,z] of b.lessons.entries()){
    const u=scale(axes[z.k],z.t)
    teach(s,u,observe(s,u).response!==labels[z.k]*sign(z.t),i)
  }
  const gains=()=>axes.map(u=>observe(s,u).gain)
  const old=gains(),goal=labels.map((v,k)=>k===j?-v:v)
  let guardTicks=0
  function guarded(undo,ctl){
    const link=wire(s,'radio',options),p=propose(s,j,link.msg,undo)
    assert(p&&link.confirm())
    const z=link.record().ticks;guardTicks+=z
    ctl?.tick(z);s.T=p.T
    if(ctl)ctl.wait(4096)
    else advanceAll(s,4096)
  }
  guarded(false)
  assert(aspect(s.T)<=9+1e-8)
  const actual=gains(),gaps=[local(s.pair),local(s.inner)],word=payload(s.inner)
  assert(actual.slice(0,2).every((x,k)=>abs(x-(j===k?-old[k]:old[k]))<1e-9))
  const edges=recover(gaps[0],abs(gaps[1])/2,.5)
  const m={visits:0,checks:0,bad:0,postBad:0,late:0,trialStarts:0,arms:0,earlyRestore:0,oppositeVisits:0,
    commits:0,restores:0,simultaneous:0,setupMoves:0,setupRad:0,outerMoves:0,outerRad:0,innerMoves:0,innerRad:0,
    disturbMoves:0,disturbRad:0,wireTicks:0,taskTicks:0,frameFaults:0,replyFaults:0,extraTicks:0,scalarChecksLost:0,scalarRoutesLost:0,
    scalarStatesLost:0,slotDisagreements:0,untouchedLost:0,holdTicks:0,edgeLoss:0,signLoss:0,guardLoss:0,wordLoss:0,undo:0,
    maxGap:0,maxGain:0,maxEdge:0,maxScore:0,maxIdle:0,maxParked:0,maxRestore:0}
  const damage=({badGrant:1,oneOfThree:1,twoOfThree:2})[world]??0
  const fault=world==='badGrant'||world==='twoOfThree'
  const ctl=machine(s,h,m,damage,world.endsWith('Three')?3:1),refs=[scoreFace(),scoreFace()]
  const rng=rngFor(3110994+71*h)
  const {cut,events,checkRate}=bank(h,world)
  const rows=[],initial=[],stable=[],bRows=[]
  function audit(undo=false) {
    const now=[local(s.pair),local(s.inner)]
    m.maxGap=max(m.maxGap,...now.map((x,i)=>abs(wrap(x-gaps[i]))))
    const d=recover(now[0],abs(now[1])/2,.5)
    const delta=d?max(...edges.map((x,k)=>abs(wrap(x-d[k])))):Infinity
    m.maxEdge=max(m.maxEdge,delta);m.edgeLoss+=+(delta>=1e-9)
    m.wordLoss+=+(payload(s.inner)!==word)
    const signs=q=>axes.every((z,k)=>observe(s,rotate(z,q*D)).response===(undo?labels:goal)[k])
    m.signLoss+=+!signs(0)
    if(!undo)m.guardLoss+=+!(signs(5)&&signs(-5))
    const g=gains().slice(0,undo?2:4)
    m.maxGain=max(m.maxGain,...g.map((x,k)=>abs(x-(undo?old:actual)[k])))
  }
  function comparator(){
    for(const [k,e] of refs.entries()){
      const v=ctl.read(k)
      const err=abs(v.x-e.x)
      m.maxScore=max(m.maxScore,err)
      if(e.j)m.maxParked=max(m.maxParked,err)
      m.scalarStatesLost+=+(err>=1e-9||v.n!==e.n||v.j!==e.j)
      const decoded=ctl.slots()[k],slot=e.j<2?0:(e.x>0?6:0)+[0,0,0,1,3][e.j]+e.votes
      m.slotDisagreements+=+(decoded!==slot)
    }
  }
  for(const {k,t,a,cue,arrives,tie,road} of events){
    const before=ctl.read(k),idle=ctl.read(1-k),peer=ctl.slots()[1-k]
    const prior=ctl.slots()[k],e=refs[k]
    const l=ctl.start(k,a),r=numerical(e,a)
    const pick=l.act(l.ask?cue:null),num=r.act(r.ask?cue:null)
    const y=arrives(pick.r),x=pick.observe(y)
    num.seen(arrives(num.r))
    m.scalarChecksLost+=+(l.ask!==r.ask);m.scalarRoutesLost+=+(pick.r!==num.r)
    m.visits++;m.checks+=+l.ask;m.late+=+!y
    m.bad+=+(!tie&&!y);m.postBad+=+(!k&&!tie&&!y&&t>=cut+4&&t<cut+16)
    audit()
    ctl.spin((2*rng()-1)*PI,(2*rng()-1)*PI)
    ctl.wait(4096);m.holdTicks+=4096
    audit();comparator()
    const after=ctl.read(k),unselected=ctl.read(1-k),slots=ctl.slots()
    m.maxIdle=max(m.maxIdle,abs(unselected.x-idle.x))
    m.untouchedLost+=+(unselected.j!==idle.j||unselected.n!==idle.n||slots[1-k]!==peer)
    m.simultaneous+=+slots.every(Boolean)
    m.trialStarts+=+(after.j===1)
    if(before.j===1){
      m.arms++
      if(!after.j)m.earlyRestore++
    }
    if(before.j>1)m.oppositeVisits++
    if(before.j&&!after.j){
      if(before.x*after.x<0)m.commits++
      else {m.restores++;m.maxRestore=max(m.maxRestore,abs(before.x-after.x))}
    }
    const entry=[t,k,a,+l.ask,l.ask?cue:'',pick.r,y,x.w,x.b,x.bit,x.heard,before.x,before.n,before.j,prior,after.x,after.n,after.j,slots[k],+r.ask,num.r,e.x,e.n,e.j,x.replies,+tie,road]
    rows.push([h,world,cut,...entry])
    const state=entry.slice(0,-2)
    if(t<cut+4)initial.push(state)
    if(k)bRows.push(state)
    if(t<cut)stable.push(state)
  }
  guarded(true,ctl);audit(true);comparator()
  m.undo=+(m.signLoss===0&&m.maxGain<1e-9)
  m.guardTicks=guardTicks
  assert(m.undo&&m.maxGap<1e-9&&m.maxEdge<1e-9&&m.maxIdle<1e-9&&!m.untouchedLost&&!m.guardLoss&&!m.wordLoss)
  if(!fault)assert(m.maxScore<1e-9&&!m.scalarStatesLost&&!m.slotDisagreements&&!m.scalarRoutesLost&&!m.scalarChecksLost&&!m.replyFaults)
  const digest=rows=>createHash('sha256').update(JSON.stringify(rows)).digest('hex')
  const bs=digest(bRows.map(r=>r.map(x=>typeof x==='number'?+x.toFixed(9):x)))
  return {record:{h,world,id,cut,checkRate,prefix:digest(initial),before:digest(stable),other:bs,...m},rows}
}
const fields='h,world,cut,t,k,advice,check,cue,route,y,word,b,ack,heard,x0,n0,j0,z0,x1,n1,j1,z1,numCheck,numRoute,numX,numN,numJ,ackSequence,tie,road'
const kinds=['lasting','brief','outage','constant','both','badGrant','oneOfThree','twoOfThree']
function compute(h,ds,idx){
  const id=idx[floor(h*idx.length/M)],bank=kinds.slice(0,h<8?8:4).map(world=>run(h,world,ds[id],id))
  for(const {record:r} of bank.slice(1,4)){
    if(r.world!=='constant')assert.equal(r.prefix,bank[0].record.prefix)
    assert.equal(r.before,bank[0].record.before)
    assert.equal(r.other,bank[0].record.other)
  }
  if(h<8){
    const simplify=a=>a.rows.map(r=>[...r.slice(3,14),r[16],r[17],...r.slice(19,24)])
    assert.deepEqual(simplify(bank[0]),simplify(bank[6]))
    assert.deepEqual(simplify(bank[5]),simplify(bank[7]))
  }
  return bank
}
function widths() {
  const out=[]
  for(const bits of [5,6,7,8,9,10,11,12,13,14,15,16]) {
    const q=t=>round(t*(2**bits)/(2*PI))*2*PI/(2**bits)
    let badSlots=0,branchError=0,peak=0
    for(let i=0;i<169;i++) {
      const z=[i%13,floor(i/13)],r=readOuter(q(encodeOuter(z)))
      badSlots+=+(r.join()!==z.join())
    }
    for(let j=1;j<=4;j++)for(let v=0;v<=100;v++)for(const sign of [-1,1]) {
      const x=sign*(.791254+v*(1-.791254)/100),u=readInner(q(encodeInner({x,j})))
      branchError+=+(u.j!==j||x*u.x<=0)
      peak=max(peak,abs(x-u.x))
    }
    out.push({bits,badSlots,parkedInputs:808,branchError,peak})
  }
  return out
}
if(!isMainThread) {
  const ds=designs(true),csv=readFileSync('../../NGI_08_20261225/evidence/fresh/clean.csv','utf8').trim().split(/\r?\n/)
  const field=csv.shift().split(',').indexOf('valid')
  const valid=csv.flatMap((line,i)=>+line.split(',')[field]?[i]:[])
  const output=[]
  for(let h=workerData;h<M;h+=parts)output.push(...compute(h,ds,valid))
  parentPort.postMessage(output)
}else{
  const output=(await Promise.all(Array.from({length:parts},async(_,workerData)=>
    (await once(new Worker(new URL(import.meta.url),{workerData}),'message'))[0]))).flat()
    .sort(({record:a},{record:b})=>a.h-b.h||kinds.indexOf(a.world)-kinds.indexOf(b.world))
  const records=output.map(r=>r.record)
  function total(rows){
    const v={histories:rows.length}
    for(const key of Object.keys(records[0]).slice(8)){
      const t=rows.map(r=>r[key]);v[key]=key.startsWith('max')?max(...t):t.reduce((a,b)=>a+b,0)
    }
    return v
  }
  const clean=total(records.filter(r=>kinds.indexOf(r.world)<5))
  const comparison=total(records.filter(r=>r.world==='lasting'&&r.h<8))
  const summary={clean,comparison,worlds:Object.fromEntries(kinds.map(k=>[k,total(records.filter(r=>r.world===k))])),widths:widths()}
  const logs=output.flatMap(r=>r.rows)
  // Count the first A response only, separately from later repeats and B.
  for(const world of kinds){
    const target=summary.worlds[world]
    const f=target.firstA={began:0,early:0,committed:0,restoredAfterTrial:0,openedAgain:0}
    for(let h=0;h<target.histories;h++){
      const a=logs.filter(r=>r[0]===h&&r[1]===world&&r[4]===0)
      const start=a.find(r=>r[16]===1)
      if(!start)continue
      f.began++
      const z=a.find(r=>r[16]!==0&&r[20]===0)
      assert(z)
      if(z[16]===1)f.early++
      else if(z[14]*z[18]<0)f.committed++
      else f.restoredAfterTrial++
      f.openedAgain+=+a.some(r=>r[3]>z[3]&&r[16]===1)
    }
  }
  const first=logs.find(r=>r[1]==='badGrant'&&r[12]!==r[13])
  assert(first)
  const sample=logs.find(r=>r[1]==='brief'&&r[4]===0&&r[16]===4)
  assert(sample)
  const paired=logs.filter(r=>r[0]===sample[0]&&['lasting','brief','outage'].includes(r[1])&&r[4]===0&&r[3]>=r[2]-1&&r[3]<r[2]+12)
  const window=logs.filter(r=>r[0]===first[0]&&['lasting','badGrant','oneOfThree','twoOfThree'].includes(r[1])&&r[4]===first[4]&&r[3]>=first[3]-8&&r[3]<=first[3]+4)
  const csv=rows=>fields+'\n'+rows.map(row=>row.join(',')).join('\n')+'\n'
  const save=(name,value)=>{
    const buf=Buffer.from(value)
    if(process.env.TRIAL_VERIFY)assert(buf.equals(readFileSync(name)),name)
    else writeFileSync(name,buf)
  }
  save('results.json',JSON.stringify({summary,records},null,1)+'\n')
  save('events.csv.gz',gzipSync(csv(logs)))
  save('firstFault.csv',csv(window))
  save('paired.csv',csv(paired))
  console.log(clean,summary.worlds.badGrant)
}
