// Harness and grader. Traffic labels are unavailable to either participant.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {make,teach,observe,local,propose,payload,advanceAll,wrap,D,angle} from '../../NGI_08_20261225/reader.mjs'
import {wire} from '../../NGI_08_20261225/channel.mjs'
import {recover} from '../../NGI_07_20261225/clock.mjs'
import {rngFor,rotate,scale,aspect} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {live} from './clock.mjs'
const {PI,min,max,abs,sign,sin,cos,asin,floor}=Math
const ds=designs(true)
const clean=readFileSync(new URL('../../NGI_08_20261225/evidence/fresh/clean.csv',import.meta.url),'utf8').trim().split(/\r?\n/)
const ok=clean.shift().split(',').indexOf('valid')
const ids=clean.flatMap((r,i)=>+r.split(',')[ok]?[i]:[])
const active=t=>abs(sin(t))>=.5-1e-12
const opts={forward:{offset:.23},reverse:{offset:.57,direction:-1},ack:{}}
function bitUpdate(p,b){
  const surprised=(1-b*p.x)/2>.60+1e-12
  p.n=surprised?(p.n+1)%4:0
  p.x=(7*p.x+b)/8
}
function scalar(state,k,a,u){
  const p=state.scores[k],d=p.x< -1e-12?-a:a
  const ask=p.n>=2||p.n===0&&abs(p.x)<=.2+1e-12
  const paid=ask&&(active(state.theta)||u<.125)
  function accept(cue){
    const r=paid?cue:d
    function finish(y){
      if(paid)state.theta+=d*r*(cos(state.theta)-(2*y-1)*sin(state.theta))/64
      bitUpdate(p,a*r*(2*y-1))
    }
    return {r,finish}
  }
  return {d,ask,paid,accept}
}
export const initial=()=>{
  const p={x:0,n:0}
  for(const b of [1,1,1,-1,-1,1,-1])bitUpdate(p,b)
  return p
}
function traffic(h,mode){
  const u=rngFor(7318919+h*3001),events=[]
  const add=(k,q,rate)=>{
    const a=u()<.5?1:-1,w=u(),road=a*(u()<rate?1:-1),coin=u()<.5?1:-1
    const ins=u(),probe=u(),tie=w<.20
    const cue=tie?coin:ins<q?road:-road
    const outcome=r=>tie?+(w<.1):+(r===road)
    events.push({k,q,a,cue,probe,tie,outcome})
  }
  if(mode.flow){
    for(let t=0;t<96;t++){
       const first=+(u()<.5)
       for(const k of [first,1-first]){
         add(k,t>=32&&t<64?.70:.95,k===1?.05:t<48?.95:.05)
       }
    }
  }else{
    for(let j=0;j<96;j++)add(0,mode.q,.95)
    add(1,mode.q,.35)
  }
  return events
}
const blank=()=>({x:0,n:0})
export function episode(h,mode){
  const index=ids[floor(ids.length*h/32)],{b,j,labels,inside,group}=ds[index],axes=b.axes
  const s=make([b.row,b.bearing,inside,.271+group])
  for(const [i,{k,t}] of b.lessons.entries()){
    const z=scale(axes[k],t)
    teach(s,z,observe(s,z).response!==labels[k]*sign(t),i)
  }
  const gains=()=>axes.map(z=>observe(s,z).gain)
  const old=gains(),targets=labels.map((x,k)=>k===j?-x:x)
  const m={visits:0,invites:0,paid:0,mistakes:0,refMistakes:0,defects:0,invDiff:0,payDiff:0,routeDiff:0,
    countDiff:0,scoreDiff:0,calDiff:0,zeroBins:0,negativeZeros:0,zeroRounding:0,nonZeroSubband:0,packetLoss:0,
    reads:0,guardChecks:0,signLoss:0,marginLoss:0,wordLoss:0,untouchedLoss:0,
    minMargin:90,maxGain:0,maxOuter:0,maxInner:0,maxEdge:0,maxScore:0,maxCal:0,maxIdle:0,maxHold:0,
    maxB:0,maxForecast:0,maxRollback:0,maxUndoGain:0,undo:0,
    editRadio:0,undoRadio:0,forward:0,reverse:0,tasks:0,hold:0,
    setupMoves:0,setupRad:0,resetMoves:0,resetRad:0,calMoves:0,calRad:0,scoreMoves:0,scoreRad:0,
    spinMoves:0,spinRad:0,faultMoves:0,faultRad:0}
  function edit(undo=false,c=null){
    const grant=wire(s,'radio',opts),p=propose(s,j,grant.msg,undo)
    assert(p&&grant.confirm())
    const cost=grant.record().ticks
    m[undo?'undoRadio':'editRadio']=cost
    c?.advanceAux(cost)
    s.T=p.T
    if(c)c.wait(4096)
    else advanceAll(s,4096)
  }
  edit()
  const width=payload(s.inner),base=local(s.pair),opening=local(s.inner),edges=recover(base,abs(opening)/2,.5)
  const expected=gains()
  assert(aspect(s.T)<=9+1e-9)
  assert(expected.slice(0,2).every((x,k)=>abs(x-(j===k?-old[k]:old[k]))<1e-9))
  function audit(undo=false){
    const M=local(s.pair),W=local(s.inner),now=recover(M,abs(W)/2,.5)
    m.guardChecks++
    m.maxOuter=max(m.maxOuter,abs(wrap(M-base)))
    m.maxInner=max(m.maxInner,abs(wrap(W-opening)))
    m.maxEdge=max(m.maxEdge,now?max(...edges.map((x,k)=>abs(wrap(x-now[k])))):PI)
    const signs=d=>axes.every((z,k)=>observe(s,rotate(z,d*D)).response===(undo?labels:targets)[k])
    m.signLoss+=+!signs(0);m.wordLoss+=+(payload(s.inner)!==width)
    if(undo){
      m.maxUndoGain=max(...gains().slice(0,2).map((v,k)=>abs(v-old[k])))
    }else{
      const normal=angle(s.T.map(([x,y])=>x*cos(M)+y*sin(M)))
      const margin=min(...axes.map(z=>asin(abs(cos(angle(z)-normal)))/D))
      m.minMargin=min(m.minMargin,margin)
      m.marginLoss+=+(!signs(-5)||!signs(5)||margin<5-1e-9)
      m.maxGain=max(m.maxGain,...gains().map((v,k)=>abs(v-expected[k])))
    }
  }
  const c=live(s,h,m,mode),f=mode.flow?blank():initial()
  const exact={theta:PI/6,scores:[blank(),{...f}]}
  c.prepare(f)
  const B=c.read(1),rng=rngFor(834701+h)
  const rows=[],first={},events=traffic(h,mode)
  for(const [t,event] of events.entries()){
    const {k,q,a,tie,probe,outcome,cue}=event
    if(!mode.flow&&!k&&t){
      c.resetA()
      exact.scores[0]=blank()
    }
    if(mode.slip&&t===96)c.perturb(mode.slip*D)
    if(!mode.flow)m.maxB=max(m.maxB,abs(wrap(c.read(1)-B)))
    const idle=c.read(1-k),actual=decode(c.read(k)),p=exact.scores[k]
    const X=p.x,N=p.n,T=exact.theta
    const ctr=scalar(exact,k,a,probe),op=c.offer(k,a,probe)
    const val=op.accept(op.paid?cue:null),num=ctr.accept(ctr.paid?cue:null)
    const y=outcome(val.route),refY=outcome(num.r)
    const r=val.finish(y)
    num.finish(refY)
    const unused=abs(wrap(c.read(1-k)-idle))
    m.visits++;m.invites+=+r.ask;m.paid+=+op.paid
    m.mistakes+=+(!tie&&!y);m.refMistakes+=+(!tie&&!refY)
    m.defects+=+(r.d!==ctr.d);m.invDiff+=+(r.ask!==ctr.ask)
    m.payDiff+=+(op.paid!==ctr.paid);m.routeDiff+=+(val.route!==num.r)
    m.maxForecast=max(m.maxForecast,abs(r.x-r.estimate))
    m.zeroBins+=+(r.estimate===0)
    m.negativeZeros+=+(r.estimate===0&&X< -1e-12)
    m.zeroRounding+=+(X===0&&r.x<0)
    m.nonZeroSubband+=+(X!==0&&abs(X)<=1e-12)
    m.packetLoss+=+(r.b!==r.b2||r.word!==r.received)
    audit()
    const before=[0,1,2].map(c.read)
    c.spin((2*rng()-1)*PI,(2*rng()-1)*PI)
    c.wait(4096)
    m.hold+=4096
    for(const z of [...s.pair,...s.inner,...c.extra])assert(z.m===0)
    audit()
    const drift=max(...before.map((v,i)=>abs(wrap(c.read(i)-v))))
    const after=decode(c.read(k)),other=decode(c.read(1-k))
    m.maxHold=max(m.maxHold,drift)
    m.maxIdle=max(m.maxIdle,unused,abs(wrap(c.read(1-k)-idle)))
    m.untouchedLoss+=+(other.n!==decode(idle).n)
    const scoreError=abs(after.x-p.x),calError=abs(wrap(c.read(2)-exact.theta))
    m.maxScore=max(m.maxScore,scoreError)
    m.maxCal=max(m.maxCal,calError)
    m.scoreDiff+=+(scoreError>=1e-9);m.countDiff+=+(after.n!==p.n);m.calDiff+=+(calError>=1e-9)
    const entry=[mode.name,h,t,k,q,a,probe,X,N,actual.x,r.x,r.word,r.received,r.estimate,ctr.d,r.d,T,r.theta,
      +r.ask,+ctr.paid,+op.paid,op.paid?cue:'',num.r,val.route,refY,y,r.b,r.b2,exact.theta,c.read(2),p.x,after.x,after.n,+tie,drift]
    rows.push(entry.join(','))
    for(const key of ['defects','calDiff','invDiff','payDiff','routeDiff','countDiff','scoreDiff'])if(m[key])first[key]??=entry
  }
  const pre=[0,1,2].map(c.read)
  edit(true,c);audit(true)
  m.maxRollback=max(...pre.map((v,k)=>abs(wrap(c.read(k)-v))))
  m.undo=+(!m.signLoss&&!m.marginLoss&&!m.wordLoss&&max(m.maxOuter,m.maxInner,m.maxEdge,m.maxGain,m.maxUndoGain,m.maxRollback)<1e-9)
  assert(m.undo&&!m.packetLoss&&m.maxHold<1e-9&&m.maxIdle<1e-9&&!m.untouchedLoss&&m.maxB<1e-9)
  if(mode.clean)assert(!Object.keys(first).length&&m.maxForecast<=1/310+1e-12,JSON.stringify(first))
  return {h,name:mode.name,index,m,first,rows}
}
export const heading='mode,h,event,k,quality,advice,probe,scalarX,scalarN,physicalX,sensedX,word,received,forecast,scalarDefault,liveDefault,scalarTheta,theta,invite,scalarPaid,paid,cue,scalarRoute,route,scalarY,y,b,returned,scalarAngleAfter,angleAfter,scalarAfter,liveAfter,count,tie,drift'
