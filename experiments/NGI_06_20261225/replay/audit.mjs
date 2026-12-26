// Standalone meter for work order 1. Run via reproduce.mjs.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import {proposal,replayProposal} from './reference-api.mjs'
import {control,shape} from './closed.mjs'
const load=p=>import(pathToFileURL(p).href)
const root=resolve(process.argv[3],'continuous')
const {make,observe,present,advance,rngFor,startRows,scale,rotate,input,degree}=
  await load(resolve(root,'receiver.mjs'))
const {portalPhysics:P}=await load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/portal-math.js'))
const {bank}=JSON.parse(readFileSync(resolve(root,'results/design.json'),'utf8'))
const ref=readFileSync(resolve(import.meta.dirname,'reference.jsonl'),'utf8').trim().split('\n').map(x=>JSON.parse(x))
const tol=1e-9, abstain=1e-10, count=128, seed=6102947
const all=(s,U)=>U.map(x=>observe(s,x))
const largest=v=>Math.max(...v.map(Math.abs))
const diff=(a,b)=>largest(a.map((x,i)=>x-b[i]))
const sums=x=>x.reduce((a,b)=>a+b,0)
const gains=v=>v.map(x=>x.gain)
const signs=v=>v.map(x=>x.response)
const vec=(n,value=0)=>Array(n).fill(value)
const first={},save=(key,row)=>{if(!(key in first))first[key]=row}
const rates={ comparisons:0, maxRaw:0,maxImaginary:0,maxPower:0,maxEnergy:0 }
const os=startRows(seed,count), ins=startRows(seed+27,count)

// Independent readback from oscillator coordinates. Evaluator only.
// Angular convention follows the actual cube weights 0, +120, −120°.
function validate(s,line,o){
  const [a,b]=s.pair.map(f=>[sums(f.x)/Math.sqrt(3),sums(f.y)/Math.sqrt(3)])
  const x=s.T[0][0]*line[0]+s.T[1][0]*line[1]
  const y=s.T[0][1]*line[0]+s.T[1][1]*line[1]
  const m=Math.hypot(...line), l=m/Math.hypot(x,y)
  const re=a[0]*b[0]+a[1]*b[1], im=a[1]*b[0]-a[0]*b[1]
  const r=l*(re*x+im*y), i=l*(im*x-re*y)
  const E=a[0]**2+a[1]**2+m*m*(b[0]**2+b[1]**2)
  const pred=[E+2*r,E-r+Math.sqrt(3)*i,E-r-Math.sqrt(3)*i].map(v=>v/3)
  rates.comparisons++
  rates.maxRaw=Math.max(rates.maxRaw,Math.abs(o.r-r))
  rates.maxImaginary=Math.max(rates.maxImaginary,Math.abs(o.i-i))
  rates.maxPower=Math.max(rates.maxPower,diff(pred,o.powers))
  rates.maxEnergy=Math.max(rates.maxEnergy,Math.abs(E-sums(o.powers)))
}

// Raw and gain targets have opposite signs on the edited line only.
// The specific complex target is -conj on edit and conj on protect.
function errors(pre,post,j){
  const role=(i,edit)=>{
    const a=pre[i],b=post[i],m=edit?-1:1
    const p=a.powers
    const target=edit?[p[0]-4*a.r/3,p[1]+2*a.r/3,p[2]+2*a.r/3]:[p[0],p[2],p[1]]
    const abs=v=>v.map(Math.abs)
    return {gain:Math.abs(b.gain-m*a.gain),raw:Math.abs(b.r-m*a.r),
      sign:!!a.response&&b.response===m*a.response,
      imag:Math.abs(b.i+m*a.i),
      unchangedPower:abs(p.map((v,k)=>b.powers[k]-v)),
      predictedPower:abs(target.map((v,k)=>b.powers[k]-v))}
  }
  const edit=role(j,true), protect=role(1-j,false)
  return {edit,protect,sign:edit.sign&&protect.sign,
    raw:Math.max(edit.raw,protect.raw),gain:Math.max(edit.gain,protect.gain),
    power:Math.max(...edit.predictedPower,...protect.predictedPower)}
}
function meter(){
  const lane=()=>({changed:vec(3),maxChange:vec(3),maxPredictionError:vec(3),maxGain:0,maxRaw:0,maxImag:0})
  return {n:0,signPairs:0,bothGains:0,bothRaw:0,predictedSix:0,edit:lane(),protect:lane()}
}
function update(r,x){
  r.n++
  r.signPairs+=+x.sign
  r.bothGains+=+(x.gain<tol)
  r.bothRaw+=+(x.raw<tol)
  r.predictedSix+=+(x.power<tol)
  for(const key of ['edit','protect']){
    const m=r[key],d=x[key]
    m.maxGain=Math.max(m.maxGain,d.gain)
    m.maxRaw=Math.max(m.maxRaw,d.raw)
    m.maxImag=Math.max(m.maxImag,d.imag)
    for(let k=0;k<3;k++){
      m.changed[k]+=+(d.unchangedPower[k]>=tol)
      m.maxChange[k]=Math.max(m.maxChange[k],d.unchangedPower[k])
      m.maxPredictionError[k]=Math.max(m.maxPredictionError[k],d.predictedPower[k])
    }
  }
}
function apply(s,U,j,error=0,match=false){
  // Matching the reference wait uses the present configuration only.
  // The 46/1 schedule has meaning only for this alternating 120° pair.
  const ticks=match?(shape(s.T,U).q>2?46:1):0
  if(ticks)advance(s,ticks)
  const pre=all(s,U)
  const out=control(s.T,U,j,pre[j].powers)
  if(!out)return {ok:false,ticks,pre}
  s.T=out.T
  P.transform(s.pair[0],'turn',out.turn+error)
  return {ok:true,ticks,pre,q:out.q}
}

function streams(mode,noise=0,settle=0){
  const name=mode+(noise?'_jitter':'')+(settle?'_settled':'')
  const start=meter(),write=meter(),checkpoint=meter()
  let extra=0,offSigns=0,offGains=0,profiles=0,clean=0,quiet=0,maxDrift=0,worst=0
  const byStep=vec(64),byEdit=vec(2),kinds={},protect=[]
  for(let i=0;i<count;i++){
    const rand=rngFor(seed+9703*i),s=make('fixed',os[i],rand()*2*Math.PI)
    const phase=rand()*2*Math.PI
    const inner=mode==='search'?make('fixed',ins[i],phase):null
    if(settle){advance(s,settle);if(inner)advance(inner,settle)}
    // All expected values are independent data on the evaluator side.
    const target=gains(all(s,input))
    let good=true,correct=true
    for(let m=0;m<64;m++){
      const j=+(rand()>.5),e=(2*rand()-1)*noise*degree
      const w=rotate(input[0],2*Math.PI*rand())
      const before=all(s,input),offset=observe(s,w),T=s.T
      const z=inner?proposal(s,inner,input,j,'search',e):apply(s,input,j,e,mode==='paced')
      assert(z.ok)
      assert(Math.abs(z.q-(m%2?1:3))<tol)
      const after=all(s,input),off=observe(s,w)
      input.forEach((x,k)=>validate(s,x,after[k]))
      const a=errors(before,after,j),b=errors(z.pre,after,j)
      update(start,a);update(write,b)
      byEdit[j]++
      extra+=z.ticks
      kinds[z.ticks]=(kinds[z.ticks]||0)+1
      offSigns+=+(offset.response!==off.response)
      offGains+=+(Math.abs(off.gain-offset.gain)>=tol)
      protect.push(a.protect.gain)
      if(a.raw>=tol)byStep[m]++
      const trace=()=>({stream:i,edit:m,selector:j,turnErrorRad:e,elapsed:z.ticks,
        oldMap:T,newMap:s.T,before,afterWait:z.pre,after})
      if(a.raw>=tol&&!noise)save(name+'_raw',trace())
      if(a.gain>=tol)save(name+'_gain',trace())
      if(!a.sign)save(name+'_sign',trace())
      target[j]*=-1
      advance(s,16)
      if(inner)advance(inner,16)
      const checked=all(s,input),residual=diff(gains(checked),target)
      const at16=errors(before,checked,j)
      update(checkpoint,at16)
      if(!noise&&at16.raw>=tol)save(name+'_raw_at_16',{...trace(),after16:checked})
      if(diff(signs(checked),target.map(Math.sign))){
        correct=false
        save(name+'_cumulative_sign',{...trace(),intended:[...target],after16:checked})
      }
      if(residual>=tol)good=false
      worst=Math.max(worst,residual)
    }
    const last=gains(all(s,input))
    advance(s,4096)
    if(inner)advance(inner,4096)
    const final=gains(all(s,input))
    const drift=diff(last,final)
    maxDrift=Math.max(maxDrift,drift)
    quiet+=+(drift<tol)
    profiles+=+correct
    clean+=+(good&&diff(final,target)<tol)
  }
  protect.sort((a,b)=>a-b)
  const stats={name,start,write,checkpoint,extra,trialTickHistogram:kinds,perClockElapsedAfterStart:
    count*(settle+64*16+4096)+extra,byEdit,rawFailuresByEdit:byStep,offSigns,offGains,
    signStreams:profiles,perfect:clean,quiet,maxDrift,worst,p95:protect[Math.floor(.95*protect.length)]}
  if(!settle){
    const r=ref[noise?6:mode==='search'?5:mode==='paced'?4:3]
    for(const [actual,reported] of [[start.bothGains,r.both],[start.signPairs,r.signs],[start.bothRaw,r.rawBoth],
        [extra,r.extraTicks],[offSigns,r.lineFlips],[offGains,r.unrelated],[clean,r.perfect],
        [profiles,r.signStreams],[quiet,r.quiet]])assert.equal(actual,reported,name)
  }
  return stats
}
const streamsOut=[streams('search'),streams('search',1),streams('closed'),streams('paced'),streams('paced',0,4096),
                  streams('search',0,4096),streams('paced',1)]

// Earlier lessons are genuine receiver updates. The meter constructs the
// correctness flag, never passing a label or any row metadata to present().
function teach(b,labels,lessons){
  const s=make('arc',b.row,b.bearing)
  lessons.forEach(({k,t},i)=>{
    const z=scale(b.axes[k],t),o=observe(s,z)
    const wrong=o.response!==Math.sign(t)*labels[k]
    const result=present(s,z,o,wrong,false)
    assert(!result.reject)
    advance(s,1)
    if(i%2===1)advance(s,4096)
  })
  assert.deepEqual(signs(all(s,b.axes.slice(0,labels.length))),labels)
  s.method='fixed';s.width=null
  return s
}
const targets=(mask,n)=>Array.from({length:n},(_,i)=>mask>>i&1?-1:1)
function learned(){
  const reported=meter(),reversed=meter(),byOrder={'01':0,'10':0}
  for(const [i,b] of bank.entries()){
    assert.deepEqual(b.axes.slice(0,2),input)
    const original=b.lessons.slice(0,2)
    byOrder[original.map(z=>z.k).join('')]++
    for(const reverse of [false,true])for(let mask=0;mask<4;mask++)for(let j=0;j<2;j++){
      const lessons=reverse?[...original].reverse():original
      const s=teach(b,targets(mask,2),lessons)
      const before=all(s,input)
      const z=apply(s,input,j)
      assert(z.ok)
      const after=all(s,input)
      advance(s,4096)
      const end=all(s,input),measured=errors(before,end,j)
      update(reverse?reversed:reported,measured)
      if(!i&&!mask&&!reverse&&!j)save('positive_example',{design:i,selector:j,before,
        q:z.q,newMap:s.T,after,end})
      if(measured.gain>=tol||!measured.sign)save('learned',{design:i,mask,j,reverse,before,after,end})
    }
  }
  for(const m of [reported,reversed]){
    assert.equal(m.n,512)
    assert.equal(m.bothGains,512)
    assert.equal(m.signPairs,512)
  }
  return {orderOfFirstTwoDesignLessons:byOrder,asRecorded:reported,oppositeOrder:reversed}
}
const pairOut=learned()
for(const mode of ['direct','protect','sizeOnly']){
  const s=teach(bank[0],[1,1],bank[0].lessons.slice(0,2)),before=all(s,input)
  const z=proposal(s,null,input,0,mode)
  const after=all(s,input)
  if(errors(before,after,0).gain>=tol)save(mode,{design:0,mask:0,selector:0,before,after,q:z.q})
}

function rotations(){
  const out={}
  for(const mode of ['closed','search']){
    let base
    const m=meter(), diffByArm={common:0,frame:0,both:0,reordered:0}
    for(let i=0;i<8;i++)for(let j=0;j<2;j++){
      for(const variant of ['base','common','frame','both','reordered']){
        const spin=(i+1)*.623,frame=(i+1)*-.423
        const bearing=variant==='both'||variant==='frame'?frame:0
        const global=variant==='both'||variant==='common'?spin:0
        const U=input.map(v=>rotate(v,bearing))
        const s=make('fixed',os[i],.217*i),inner=mode==='search'?make('fixed',ins[i],1+i):null
        P.transform(s.pair[0],'turn',global+bearing)
        P.transform(s.pair[1],'turn',global)
        const before=all(s,U)
        const V=variant==='reordered'?[...U].reverse():U,k=variant==='reordered'?1-j:j
        const z=inner?proposal(s,inner,V,k,'search'):apply(s,V,k)
        assert(z.ok)
        const after=all(s,U)
        advance(s,4096)
        const end=all(s,U)
        update(m,errors(before,end,j))
        const readings=[...before,...after,...end].flatMap(o=>[o.gain,o.r,...o.powers])
        if(variant==='base')base=readings
        else diffByArm[variant]=Math.max(diffByArm[variant],diff(base,readings))
      }
    }
    assert.equal(m.bothGains,m.n)
    assert.equal(m.signPairs,m.n)
    out[mode]={perRun:m,maximumDiscrepancyAcrossGainRawAndPowers:diffByArm}
  }
  return out
}
const rotationOut=rotations()

function tiny(){
  const out=[]
  for(const probe of ['projection','weak_input'])for(const factor of [.99,1.01])
    for(const err of [0,1e-12,-1e-12])for(const mode of ['closed','search']){
      const s=make('fixed',os[0],.51),inner=mode==='search'?make('fixed',ins[0],.29):null
      advance(s,4096)
      const o=observe(s,input[0]),r=Math.hypot(o.r,o.i)
      const bearing=probe==='projection'?Math.acos(factor*abstain/r):0
      P.transform(s.pair[0],'turn',bearing-Math.atan2(o.i,o.r))
      const V=[scale(input[0],probe==='weak_input'?factor*abstain/r:1),input[1]]
      const before=all(s,V)
      const z=inner?proposal(s,inner,input,0,'search',err):apply(s,input,0,err)
      const after=all(s,V)
      advance(s,4096)
      const end=all(s,V)
      const record={probe,mode,factor,turnErrorRad:err,unitWrite:true,magnitude:Math.hypot(...V[0]),
        ticks:z.ticks,before:before[0],after:after[0],end:end[0],pairGainError:errors(before,end,0).gain,
        correctPairSigns:errors(before,end,0).sign}
      out.push(record)
      if(factor>1&&!record.correctPairSigns)save('near_limit',record)
    }
  return out
}

function gaps(){
  // Exercise both cyclic directions. Each refusal/error is a fresh run.
  // Fixed common frame for reproducible rounding in the nearly singular cases.
  const out=[]
  for(const degrees of [0,1e-7,.0001,.01,1,60,89,90,100,120,2*Math.atan(2)/degree,130,170,179.9999,180])
    for(const frame of [0,.719,1.367])for(const orient of [1,-1])for(const mode of ['closed','analytic','search']){
      const u=rotate([1,0],frame),v=degrees===180?scale(u,-1):rotate(u,orient*degrees*degree)
      const U=[u,v],s=make('fixed',os[0],.471),inner=mode==='search'?make('fixed',ins[0],.29):null
      const before=all(s,U)
      const record={degrees,frame,orient,mode}
      try{
        const z=inner?proposal(s,inner,U,0,'search'):mode==='closed'?apply(s,U,0):proposal(s,null,U,0,mode)
        record.ticks=z.ticks
        if(!z.ok)record.status='refused'
        else{
          const after=all(s,U)
          const across=errors(z.pre,after,0)
          advance(s,4096)
          const end=all(s,U),measured=errors(before,end,0)
          const [[a,b],[c,d]]=s.T
          Object.assign(record,{q:z.q,aspect:Math.max(z.q,1/z.q),determinant:a*d-b*c,
            status:measured.gain<tol&&measured.sign?'pass':'miss',signs:measured.sign,
            gainError:measured.gain,rawWriteError:across.raw,powerWriteError:across.power})
          if(record.status==='miss'){
            const reason=degrees===0||degrees===180?'_singular_miss':'_gap_miss'
            save(mode+reason,{...record,before,after,end})
          }
        }
      }catch(error){
        // Only the known arithmetic failure class belongs in the table.
        if(error.code!=='ERR_ASSERTION'||!error.message.includes('Number.isFinite(gain)')||
          !(mode==='analytic'||(mode==='search'&&degrees===180)))throw error
        record.status='invalid arithmetic'
        record.ticks=0
      }
      if(record.status!=='pass'&&degrees>0&&degrees<180)save(mode+'_first_nonsingular_gap',{...record,before})
      out.push(record)
    }
  return out
}
const tinyOut=tiny(),gapOut=gaps()

// Independent evaluator. The signs of a 2D normal are constant on each
// open arc cut out by the eight perpendicular rays. No meter reaches the learner.
function separable(U,labels){
  const edges=U.flatMap(([x,y])=>[Math.atan2(x,-y),Math.atan2(-x,y)]).sort((a,b)=>a-b)
  return edges.some((x,k)=>{
    const m=(x+(edges[k+1]??(edges[0]+2*Math.PI)))/2
    return U.every(([a,b],i)=>(a*Math.cos(m)+b*Math.sin(m))*labels[i]>0)
  })
}

function witnessFour(){
  const rows=startRows(311751,bank.length)
  let found=new Set()
  for(const [i,b] of bank.entries())for(let code=0;code<16;code++){
    const labels=targets(code,4)
    if(!separable(b.axes,labels))continue
    for(let j=0;j<2;j++){
      const wanted=labels.map((a,k)=>j===k?-a:a),possible=separable(b.axes,wanted)
      const run=privileged=>{
        const s=teach(b,labels,b.lessons)
        const inner=make('fixed',rows[i],.271+i)
        advance(inner,8196)
        const before=all(s,b.axes)
        const z=privileged?replayProposal(s,inner,input,b.axes.slice(2),j):proposal(s,inner,input,j,'search')
        const after=all(s,b.axes)
        advance(s,4096)
        const end=all(s,b.axes)
        return {accepted:!!z,ratio:z?.r??null,before,after,end,
          correct:!diff(signs(end),wanted),primaryError:errors(before,end,j).gain,
          secondaryError:diff(gains(before).slice(2),gains(end).slice(2))}
      }
      const ordinary=run(false)
      const type=ordinary.correct?'both_later_signs_ok':possible?'avoidable':'infeasible'
      if(found.has(type))continue
      const privileged=run(true)
      assert.equal(privileged.accepted,possible)
      assert.equal(privileged.correct,possible)
      if(!possible)assert(diff(gains(privileged.before),gains(privileged.end))<tol)
      save('four_'+type,{design:i,code,selector:j,labels,wanted,axes:b.axes,possible,ordinary,privileged})
      found.add(type)
      if(found.size===3)return
    }
  }
  assert.fail('Failed to recover all four-line witness classes')
}
witnessFour()
assert(Math.max(rates.maxPower,rates.maxEnergy,rates.maxRaw,rates.maxImaginary)<tol)
console.log(JSON.stringify({streams:streamsOut,learned:pairOut,rotations:rotationOut,
  threshold:tinyOut,gaps:gapOut,first,readback:rates}))
