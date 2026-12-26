
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
const [repo,viewer,simplex,inspector] = process.argv.slice(2)
const lab = name=>import(pathToFileURL(resolve(repo,'notebook/TriOcta_Lab/web',name+'.js')).href)
const {portalPhysics:P,target}=await lab('portal-math')
const {prepared,write,free}=await lab('portal-gate-math')
function load(file,key='data'){
  let line=readFileSync(file,'utf8').split('const '+key+'=')[1].split('\n')[0]
  for(let j=line.lastIndexOf('}');j>0;j=line.lastIndexOf('}',j-1)){
    try{return JSON.parse(line.slice(0,j+1))}catch{}
  }
  throw Error('Missing JSON in '+file)
}
const data=load(viewer),mesh=load(simplex,'mesh'),info=load(inspector)
const {shell,faces,resize}=data
assert.deepEqual({shell,faces},mesh)
const source=JSON.parse(readFileSync(resolve(repo,'notebook/043_Monster_Cube/geometry.json'),'utf8'))
assert.deepEqual(shell,source.shell);assert.deepEqual(faces,source.faces)
assert.equal(resize.length,512)
console.log('Inspector choices changed',info.trans.filter(x=>x.weakPaid!==x.strongPaid).length,
            'of',info.trans.length,'errors saved vs shuffle',info.shuffle.map(s=>[s.case,s.shuffledErrors-s.ownErrors]))
const {cos,sin,PI,hypot,abs,sqrt,exp,max,min,floor}=Math, tau=2*PI,rad=PI/180
const array=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const sum=xs=>xs.reduce((a,b)=>a+b,0),mean=xs=>sum(xs)/xs.length
const dot=(w,t)=>w[0]*cos(t)+w[1]*sin(t),mod=x=>x-floor(x)
const out=x=>+x.toFixed(8)
const neighbors=shell.map(()=>new Set()),edges=new Map()
for(const f of faces)f.forEach((a,j)=>{
  const b=f[(j+1)%f.length],key=[min(a,b),max(a,b)].join(',')
  neighbors[a].add(b);neighbors[b].add(a)
  edges.set(key,(edges.get(key)||0)+1)
})
const groups=Array.from(edges).filter(e=>e[1]===2).map(([k])=>{
  const [a,b]=k.split(',').map(Number)
  return [...new Set([...neighbors[a],...neighbors[b]])].sort((x,y)=>x-y)
}).sort((a,b)=>a[0]-b[0])
assert.deepEqual(groups.map(g=>g.length),[6,6,6])
assert.equal(new Set(groups.flat()).size,18)
const group=shell.map((_,i)=>groups.findIndex(g=>g.includes(i)))
console.log('Groups',groups)
function pose(t,b){
  const a=b/(2*cos((mod(t*3/tau)-.5)*tau/3)),c=a*cos(t),s=a*sin(t)
  return [...shell,...shell.map(([x,y,z])=>[c*x-s*y,s*x+c*y,a*z]),[0,0,0]]
}
function open(p,i,j){
  const a=p[i],b=p[j]
  for(let k=0;k<37;k++)if(k!==i&&k!==j){
    const q=p[k]
    if((a[0]-q[0])*(b[0]-q[0])+(a[1]-q[1])*(b[1]-q[1])+(a[2]-q[2])*(b[2]-q[2])<=1e-11)return false
  }
  return true
}
const pairs=[]
for(let i=0;i<37;i++)for(let j=i+1;j<37;j++)pairs.push({i,j,count:0})
const scans=1440
for(let n=0;n<scans;n++){
  const p=pose(tau*(n+.5)/scans,.84)
  for(const q of pairs)q.count+=+open(p,q.i,q.j)
}
console.log('Sampled always/switch/never',[pairs.filter(q=>q.count===scans).length,
  pairs.filter(q=>q.count>0&&q.count<scans).length,pairs.filter(q=>!q.count).length])
for(const same of [false,true]){
  const sub=pairs.filter(q=>q.i<18&&q.j>=18&&q.j<36&&(group[q.i]===group[q.j-18])===same)
  console.log('Same group?',same,sub.length,'ever',sub.filter(q=>q.count).length)
}
const slots=360,L=12,full=(1<<L)-1,ids=[3,10,0],zero=[0,0]
const e=t=>[cos(t),sin(t)]
const T=(t,w)=>(t+w[0]*sin(t)+w[1]*(1-cos(t)))/tau
const rot=([x,y],t)=>[x*cos(t)-y*sin(t),x*sin(t)+y*cos(t)]
function arc(i,w,mode){
  const r=hypot(...w),seed=(group[i]*120-45)*rad
  function test(t){
    const q=mode==='equal'?(dot(w,t)-r*r/2)/(1+r/2):dot(w,t)
    return open(pose(t,.885+.14*q),i,19)
  }
  assert(test(seed))
  function end(s){
    let a=seed,b=a+s*80*rad
    assert(!test(b))
    for(let j=0;j<42;j++){const m=(a+b)/2;if(test(m))a=m;else b=m}
    return (a+b)/2
  }
  const lo=end(-1),hi=end(1)
  return {lo,hi,mid:(lo+hi)/2,width:hi-lo}
}
const base=ids.map(i=>arc(i,zero,'fixed'))
console.log('Angle windows (deg)',base.map(q=>[q.lo/rad,q.hi/rad].map(out)))
const W=base[0].width
const recover=d=>[0,1].map(k=>tau/(3*sin(W/2))*sum(d.map((x,i)=>x*e(base[i].mid)[k])))
const dist=(a,b)=>hypot(a[0]-b[0],a[1]-b[1])
function schedule({lo,hi},clock){
  const start=T(lo,clock),span=T(hi,clock)-start
  const bits=array(slots,j=>+(mod((j+.5)/slots-start)<span))
  return {span,bits}
}
function hist(bits){
  const h=new Map()
  let m=sum(bits.slice(0,L).map((v,i)=>v<<i))
  for(let i=0;i<slots;i++){
    h.set(m,1+(h.get(m)||0))
    m=(m>>1)|(bits[(i+L)%slots]<<(L-1))
  }
  return h
}
const histograms=new Map(),errorExact=[],errorSlots=[],totals=[],biasWrong=[]
const masks=new Set([0,full])
for(const w of resize){
  const wr=rot(w,tau/3)
  const fixed=base.map(a=>schedule(a,w))
  totals.push(sum(fixed.map(f=>f.span)))
  errorExact.push(dist(w,recover(fixed.map(f=>f.span))))
  errorSlots.push(dist(w,recover(fixed.map(f=>mean(f.bits)))))
  const scaled=ids.map(i=>arc(i,w,'equal'))
  biasWrong.push(dist(w,recover(scaled.map(a=>schedule(a,w).span))))
  for(const [k,i] of ids.entries()){
    const bare=arc(i,w,'raw')
    for(const [name,a,c] of [['uniform',base[k],zero],['timing',base[k],w],
        ['size',bare,zero],['both',bare,w],['equal',scaled[k],w],['rotate',arc(i,wr,'equal'),wr]]){
      const {span,bits}=schedule(a,c),h=hist(bits),key=name+' O'+i
      if(!histograms.has(key))histograms.set(key,[])
      histograms.get(key).push({span,h})
      for(const m of h.keys())masks.add(m)
    }
  }
}
console.log('Masks',masks.size,'timing sum min/max',min(...totals),max(...totals))
console.log('Coefficient errors exact max, sampled mean/max, misapplied mean',
 max(...errorExact),mean(errorSlots),max(...errorSlots),mean(biasWrong))
const prep=['A','B'].map(side=>array(4,c=>prepared(side,0,c,'Z')))
const pair=(ac,bc)=>[prep[0][ac],prep[1][bc]]
const steps=m=>array(L,i=>({i,enabled:Boolean(m&(1<<i))}))
function pass(m,ac,bc,sign,kind='scale'){
  const plan={steps:steps(m),stop:L}
  const {b}=write(pair(ac,bc),{a:'Z',b:'Z',message:kind,beta:0,route:'spring'},plan,sign)
  assert(Number.isFinite(b.h)&&Number.isFinite(b.v)&&b.m===0)
  return b
}
const lags=[0,16,60,128],store=new Map()
let phaseGap=0,firstGap=0
for(const bits of [1,3,63,63<<6,1<<11])masks.add(bits)
for(const m of masks){
  const rows=[]
  for(let ac=0;ac<4;ac++)for(let bc=0;bc<4;bc++){
    const x=[1,-1].map(s=>pass(m,ac,bc,s)),p=[1,-1].map(s=>pass(m,ac,bc,s,'phase'))
    const obs=b=>[b.h,b.v]
    const series=[];let t=0
    for(const lag of lags){
      while(t<lag){for(const b of [...x,...p])free(b,'Z');t++}
      series.push(x.map(obs))
      phaseGap=max(phaseGap,dist(...p.map(obs)))
      if(m===1)firstGap=max(firstGap,dist(...x.map(obs)))
    }
    rows.push(series)
  }
  store.set(m,rows)
}
console.log('Max phase gap, amplitude first-slot-only gap',phaseGap,firstGap)
function cdf(x){
  if(x===0)return .5
  const a=abs(x),t=1/(1+.2316419*a)
  const q=exp(-a*a/2)/sqrt(tau)*t*(.319381530+t*(-.356563782+t*(1.781477937+t*(-1.821255978+t*1.330274429))))
  return x<0?q:1-q
}
function score(m,li,sigma,mode){
  return mean(store.get(m).map((row,k)=>{
    const [x,y]=row[li]
    if(mode==='oracle')return cdf(dist(x,y)/(2*sigma))
    const [a,b]=store.get(full)[mode==='offset'?(k+4)%16:k][li]
    const n=dist(a,b)
    if(n===0)return .5
    const z=q=>sum(q.map((val,i)=>((val-b[i])-.5*(a[i]-b[i]))*(a[i]-b[i])))/(n*sigma)
    return .5*(cdf(z(x))+cdf(-z(y)))
  }))
}
const settings=[[0,1e-9,'fixed'],[1,1e-9,'fixed'],[2,1e-9,'fixed'],[3,1e-9,'fixed'],
   [0,1e-9,'oracle'],[0,1e-9,'offset'],[0,1e-10,'fixed'],[0,1e-8,'fixed']]
const scores=new Map([...masks].map(m=>[m,settings.map(a=>score(m,...a))]))
console.log('Direct tests',settings)
for(const m of [0,1,3,1<<11,63,63<<6,full])console.log(m,scores.get(m).map(out).join(' '))
const rates=new Map()
for(const [name,records] of histograms){
  const x=records.map(q=>settings.map((_,j)=>sum([...q.h].map(([m,n])=>n*scores.get(m)[j]))/slots))
  rates.set(name,x)
  console.log(name,out(mean(records.map(q=>q.span))),settings.map((_,j)=>out(mean(x.map(r=>r[j])))).join(' '))
}
for(const key of ['timing','equal','rotate']){
  const vs=ids.map(i=>rates.get(key+' O'+i).map((r,k)=>r[0]-rates.get('uniform O'+i)[k][0]))
  console.log(key,'improved',vs.map(v=>v.filter(y=>y>1e-12).length),'mean gain pooled',mean(vs.flat()))
}
// An observer on B measures the union of three windows, with one force at most.
const observed=[],wrongLaw=[]
let errors=0,minOn=Infinity,maxOff=0,readCount=0
let geometryChecks=0
function verifySamples(spans,w,mode){
  for(let n=0;n<slots;n++){
    let x=0,y=tau
    for(let a=0;a<44;a++){
      const t=(x+y)/2
      if(T(t,w)<(n+.5)/slots)x=t;else y=t
    }
    const t=(x+y)/2,r=hypot(...w)
    const q=mode==='timing'?0:(dot(w,t)-r*r/2)/(1+r/2)
    const points=pose(t,.885+.14*q)
    ids.forEach((id,k)=>{
      assert.equal(+open(points,id,19),spans[k][n])
      geometryChecks++
    })
  }
}
function observe(w,mode,j){
  const spans=ids.map((id,k)=>schedule(mode==='timing'?base[k]:arc(id,w,'equal'),w).bits)
  verifySamples(spans,w,mode)
  const a=P.copy(prep[0][j%4]),b=P.copy(prep[1][floor(j/4)%4])
  const lengths=[];let last=false
  for(let n=0;n<slots;n++){
    const count=sum(spans.map(t=>t[n]));assert(count<=1)
    const v=b.v,h=b.h,force=count?-.1*(h-target)*P.gate(a.h):0
    free(a,'Z');P.step(b,0,-.30*(h-target)+force,.8,'Z')
    const residual=abs(b.v-.8*v-.05*b.z+.30*(h-target))
    const heard=residual>1e-8
    if(heard&&!last)lengths.push(0)
    if(heard)lengths[lengths.length-1]++
    last=heard
    if(count)minOn=min(minOn,residual);else maxOff=max(maxOff,residual)
    if(heard!==Boolean(count))errors++
    readCount++
  }
  assert.equal(lengths.length,3)
  const estimate=recover(lengths.map(n=>n/slots))
  return {err:dist(w,estimate),via:estimate,b,lengths}
}
for(const [j,w] of resize.entries()){
  const {err}=observe(w,'timing',j)
  observed.push(err);wrongLaw.push(observe(w,'equal',j).err)
}
console.log('Local observer',readCount,errors,'max off/min on',maxOff,minOn,
 'timing error mean/max',mean(observed),max(...observed),'wrong law mean',mean(wrongLaw))
// Write the measured vector into two additional triads relative to B.
// No teacher data, reward, template or stored vector enters the evolution.
const R=.75
function limit(w){const f=max(1,hypot(...w)/R);return w.map(x=>x/f)}
function encode(b,w){
  const phi=Math.atan2(w[1],w[0]),beta=Math.acos(min(1,hypot(...w)/R))
  return [b,...[1,-1].map(sign=>{
    const cell=P.copy(b);P.transform(cell,'turn',phi+sign*beta);return cell
  })]
}
function decode([b,c,d]){
  const a=P.angle(b),x=e(P.angle(c)-a),y=e(P.angle(d)-a)
  return x.map((v,i)=>R*(v+y[i])/2)
}
function hold(cells){
  for(let u=0;u<4096;u++)for(const s of cells)free(s,'Z')
  return decode(cells)
}
function deploy(w,k){
  const {span,bits}=schedule(base[k],w),h=hist(bits)
  const acc=sum([...h].map(([m,n])=>n*scores.get(m)[0]))/slots
  return {span,acc}
}
const maximumIndex=xs=>xs.indexOf(max(...xs))
const rows=[]
for(const [j,trained] of resize.entries())for(let k=0;k<3;k++){
  const w=rot(trained,k*tau/3)
  const {b,via,lengths}=observe(w,'timing',j)
  const raw=limit(via)
  const kept=hold(encode(b,raw))
  const wrong=rot(kept,tau/3)
  const destination=q=>maximumIndex(base.map(a=>schedule(a,q).span))
  const teacher=deploy(w,k),student=deploy(kept,k),slip=deploy(wrong,k)
  const label=maximumIndex(lengths)
  const simple=e(base[label].mid).map(x=>R*x)
  const discrete=deploy(simple,k)
  const patternError=q=>sqrt(mean(base.map(a=>(schedule(a,q).span-schedule(a,w).span)**2)))
  rows.push({labelCorrect:+(label===k),winnerTime:discrete.span,winnerAcc:discrete.acc,
    copyRMS:patternError(kept),winnerRMS:patternError(simple),
    teacher:teacher.span,student:student.span,slip:slip.span,
    erased:deploy(zero,k).span,accuracy:student.acc,slippedAccuracy:slip.acc,
    recoveredError:dist(w,kept),drift:dist(raw,kept),right:+(destination(kept)===k),
    wrongRight:+(destination(wrong)===k),agree:+(destination(w)===destination(kept)),
    improved:+(student.span>W/tau),beatsUniform:+(student.acc>rates.get('uniform O3')[0][0])})
}
console.log('Hold comparisons',rows.length,'observer reads/errors',readCount,errors,maxOff,minOn)
for(const key of Object.keys(rows[0])){
  const values=rows.map(r=>r[key]);assert(values.every(Number.isFinite))
  console.log(key,'mean/max/min/sum',mean(values),max(...values),min(...values),sum(values))
}
console.log('Direct geometry comparisons',geometryChecks)
assert.equal(errors,0)
assert.equal(phaseGap,0)
assert.equal(firstGap,0)
assert(max(...errorExact)<1e-10)
assert(rows.every(r=>r.drift<1e-10))
// Two deliberately prescribed teaching examples. The receiver never sees demand.
const mix=(p,f)=>sum(p.map((a,i)=>a*f(i)))
const demand=[[.50,.45,.05],[.50,.05,.45]]
const ideal=demand.map(p=>{
  const v=[0,1].map(j=>mix(p,i=>e(base[i].mid)[j]))
  return v.map(x=>R*x/hypot(...v))
})
const copies=ideal.map(w=>{
  const {via,b,lengths}=observe(w,'timing',0)
  assert.equal(maximumIndex(lengths),0)
  return hold(encode(b,limit(via)))
})
for(const [j,p] of demand.entries()){
  const choices={uniform:zero,winner:e(base[0].mid).map(a=>a*R),
                 optimal:ideal[j],copy:copies[j],swapped:copies[1-j]}
  for(const [arm,q] of Object.entries(choices)){
    const d=ids.map((_,i)=>deploy(q,i))
    console.log('Designed',j,arm,'weighted open, sign',out(mix(p,i=>d[i].span)),out(mix(p,i=>d[i].acc)))
  }
}
assert.equal(errors,0)
console.log('All local reads, errors, direct comparisons',readCount,errors,geometryChecks)
