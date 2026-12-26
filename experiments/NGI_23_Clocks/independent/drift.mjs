// NGI 23. Hidden upper timing. No changes to either native trajectory.
import {read,simulate,az,dist,readZ,defaults} from '../../NGI_18_Encounter/observer.mjs'
import {listener} from '../../NGI_22_Recovery/mirror/mirror.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'

const mod=(n,k=3)=>(n%k+k)%k
const A=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const phases=A(12,i=>i), pins=[0,1,2], rad=Math.PI/180
const rng=(s,i)=>{
 let x=Math.imul(s,0x9e3779b1)^Math.imul(i+1,0x85ebca6b)
 x=Math.imul(x^(x>>>16),0x7feb352d);x=Math.imul(x^(x>>>15),0x846ca68b)
 return ((x^(x>>>16))>>>0)/4294967296
}
// Same normalized-packet cone relaxation as NGI 22 mirror.mjs.
const dir=pins.map(i=>[Math.cos(rad*az(i)),Math.sin(rad*az(i)),0])
const planes=dir.map(x=>[[0,0,1],...dir.map(y=>x.map((q,i)=>q-y[i]))])
const macro=phases.map(i=>{
 const a=i*Math.PI/6,s=Math.sign(Math.cos(3*(a-.244)))
 return [s*Math.cos(a),s*Math.sin(a),s]
})
const proj=(v,w)=>v[0]*w[0]+v[1]*w[1]+v[2]*w[2]+1e-12
function possible(C,M,j){
 let lo=0,hi=1
 for(const n of planes[j]){
  const a=proj(C,n),b=proj(M,n)
  if(a<0&&b<0)return false
  if(a<0)lo=Math.max(lo,-a/(b-a))
  if(b<0)hi=Math.min(hi,a/(a-b))
 }
 return lo<=hi+1e-14
}
// Sanitation boundary. Input is indexed by lower t with nulls on all silences.
function measure({bearing,change,packet:w}){
 const j=mod(Math.floor((bearing-30+1e-10)/120))
 const d=change?j:pins.find(x=>x!==j&&dist(bearing,az(x))<=82+1e-9)
 assert(d!==undefined)
 const area=(i,j)=>(w[2*i]*w[2*j+1]-w[2*i+1]*w[2*j])/2
 const C=[area(1,2),area(2,0),area(0,1)]
 // A 4-bit set of compatible post-event sign pairs for each upper macro phase.
 const allow=macro.map(M=>(possible(C,M,mod(d-1))?3:0)|(possible(C,M,mod(d+1))?12:0))
 return {j,d,change,allow}
}
const sign=b=>b?1:-1
const spread=A(16,m=>[0,1,2,3].reduce((r,i)=>r|((m>>i&1)*15<<(4*i)),0))
const dst=m=>(m|m>>4|m>>8|m>>12)&15
const src=m=>+(!!(m&15))|2*!!(m&240)|4*!!(m&3840)|8*!!(m&61440)
// Encoded edge (pre,post) is bit 4*pre+post. Bit 0 lower, bit 1 upper.
function routes(t,a,b){
 let mask=0
 for(let x=0;x<4;x++)for(let y=0;y<4;y++){
  const f=!!((x^y)&1),g=!!((x^y)&2)
  if(g&&t<=30||f&&t<46)continue
  if(a&&a.change!==f)continue
  if(a&&b&&g!==(mod(a.j-sign(y&1))===mod(b.d+sign(y&2))))continue
  mask|=1<<(4*x+y)
 }
 return mask
}
const modes=['calibrated','registered','fixed','bank','slew','pins','oracle']
// Each row represents launch at k=t-15. In slew mode each step advances
// the upper sample by 1, 2 or 3 positions for two lower ticks.
function infer(obs,mode,oracle=null,route=routes){
 const width=['registered','calibrated','pins','oracle'].includes(mode)?1:mode==='bank'?36:12
 const slew=mode==='slew'
 const n=obs.length/2-8
 const E=new Uint16Array(n*width),forward=new Uint8Array(E.length)
 const h=A(width,i=>i%12)
 let fail=-1
 for(let r=0;r<n;r++){
  const t=16+2*r,k=t-15,b=obs[t],base=route(t,obs[t-30],b)
  const q=r*width,last=q-width
  let any=0
  for(let i=0;i<width;i++){
   const shift=mode==='bank'?h[i]+(Math.floor(i/12)-1)*Math.floor(k/240):h[i]
   const p=mode==='oracle'?oracle[k]:mod(k+shift,12)
   const m=!b||mode==='pins'?15:mode==='calibrated'?b.localMask:b.allow[p]
   const e=E[q+i]=base&(m*0x1111)
   let before=r?forward[last+i]:15
   if(r&&slew)before|=forward[last+(i+11)%12]|forward[last+(i+1)%12]
   any|=forward[q+i]=dst(e&spread[before])
  }
  if(!any&&fail===-1)fail=t
 }
 const result=[],v0=new Uint8Array(width),v1=new Uint8Array(width)
 for(let r=0;r<n;r++){
  const t=16+2*r,b=obs[t]
  if(!b)continue
  let v=v0.fill(15),w=v1
  const end=Math.min(n-1,r+7)
  for(let u=end;u>r;u--){
   const q=u*width
   for(let i=0;i<width;i++)w[i]=src(E[q+i]&(v[i]*0x1111))
   if(slew)for(let i=0;i<width;i++)v[i]=w[i]|w[(i+1)%12]|w[(i+11)%12]
   else [v,w]=[w,v]
  }
  let pair=0,phase=0
  for(let i=0;i<width;i++){
   const m=forward[r*width+i]&v[i]
   pair|=m
   if(m){
    const shift=mode==='bank'?h[i]+(Math.floor(i/12)-1)*Math.floor((t-15)/240):h[i]
    phase|=1<<mod(shift,12)
   }
  }
  const exit=pair&&!(pair&3)?mod(b.d+1):pair&&!(pair&12)?mod(b.d-1):null
  result.push({t,deadline:16+2*end,exit,phase,pair})
 }
 return {result,fail}
}
// Only preparation and grading from here on see the original records.
const conditions=['sync','shift','drift','jitter','gate1','coDrift']
function timing(seed,condition,n){
 const initial=1+Math.floor(11*rng(seed,7307)),rate=rng(seed,7308)<.5?-1:1
 let delta=['sync','gate1'].includes(condition)?0:initial
 return A(n,k=>{
  if(condition==='drift'||condition==='coDrift')delta=initial+rate*Math.floor(k/240)
  if(condition==='jitter'&&k&&k%173===0)delta+=rng(seed,7400+k)<.5?-1:1
  return k+delta
 })
}
// Each end has its own local gate phase. A tick can launch in both directions.
// Preserve exchange, local flip on geometric meeting and fixed flight time.
// Message verdicts do not enter that policy and are omitted here.
function twoCalendars(L,U,indices,condition){
 const mask=simulate(L.series,{origin:30},12).frames.map(f=>f.g.mask)
 assert.deepEqual(mask,A(12,i=>i%2?2:1))
 const flights=[[],[]],poles=[1,1],frames=[]
 for(let t=0;t<indices.length;t++)for(let side=0;side<2;side++){
  const k=side?indices[t]:t,B=side?U:L
  const local=side&&condition==='gate1'?t+1:k
  const Z=readZ(B.series,k,defaults),due=flights[1-side][t-15]??null
  const launch=Z.valid&&Z.side===2*side-1&&!!(mask[local%12]&(1<<side))
  const inReach=!!due&&launch&&dist(Z.angle,az(due.dest))<=defaults.width+1e-9
  const flip=inReach&&due.dest===Z.j
  if(flip)poles[side]*=-1
  if(launch)flights[side][t]={t,j:Z.j,dest:mod(Z.j-poles[side]),spin:-poles[side],side:2*side-1,payload:B.omega[k]}
  if(!side)frames.push({t,Z,inReach,due,flip,out:flights[side][t]??null})
 }
 if(condition==='gate1'){
  assert(frames.every(f=>!f.inReach))
  assert(flights[1].every((_,k)=>k%2===0))
 }
 return frames
}
function experiment(L,U,seed,condition){
 const n=condition==='sync'?5000:4960,indices=timing(seed,condition,n)
 assert(indices.every(i=>i>=0&&i<5000))
 if(['gate1','coDrift'].includes(condition))return {frames:twoCalendars(L,U,indices,condition),indices}
 const series={t:A(n,i=>i)}
 for(const key in L.series)if(key!=='t')series[key]=A(n,t=>t%2?U.series[key][indices[t]]:L.series[key][t])
 const {frames}=simulate(series,{origin:30})
 for(const f of frames)assert.equal(f.g.mask,f.t%2?2:1)
 if(condition==='sync'){
  const separate=twoCalendars(L,U,indices,condition)
  for(let t=0;t<n;t+=2){
   const a=separate[t],b=frames[t]
   assert.equal(a.inReach,b.inReach);assert.equal(a.flip,b.flip)
   assert.equal(a.due?.j,b.due?.j);assert.equal(a.due?.dest,b.due?.dest)
   assert.equal(a.out?.j,b.out?.j);assert.equal(a.out?.dest,b.out?.dest);assert.equal(a.out?.spin,b.out?.spin)
  }
 }
 return {frames,indices}
}
export {experiment,infer,measure,rng}
if(import.meta.main){
const results=[],errors=[]
for(let seed=35100;seed<35228;seed++){
 const L=read(process.argv[2],seed),U=read(process.argv[2],seed+10000)
 for(const condition of conditions){
  const {frames,indices}=experiment(L,U,seed,condition),events=frames.filter(f=>!(f.t%2)&&f.inReach)
  const oracle=indices.map(x=>x%12)
  for(const loss of [0,10]){
   const tape=Array(frames.length).fill(null)
   for(const f of events)if(rng(seed,f.t)>=loss/100)
    tape[f.t]={bearing:f.Z.angle,change:f.flip,packet:f.due.payload}
   const local=listener('calibrated')
   const obs=tape.map((x,t)=>{
    if(!x)return null
    const m=measure(x),l=local({...x,local:L.omega[t]},t)
    assert.equal(m.d,l.d)
    m.localMask=l.conflict?0:l.j===null?15:l.post===1?12:3
    return m
   })
   for(const mode of modes){
    const {result,fail}=events.length?infer(obs,mode,mode==='oracle'?oracle:null):{result:[],fail:-1}
    const rec={condition,loss,mode,seed,eligible:events.length,heard:result.length,correct:0,wrong:0,ambiguous:0,blocked:0,conflicts:+(fail>=0),uniquePhase:0,wrongPhase:0,active:+!!result.length}
    const valid=['oracle','slew','pins'].includes(mode)||condition==='sync'||mode==='bank'&&condition!=='jitter'||mode==='fixed'&&condition==='shift'
    for(const {t,deadline,exit,phase,pair} of result){
     const truth=frames[t].due.j
     assert.equal(frames[t].due.dest,obs[t].d)
     if(valid&&['fixed','bank','slew'].includes(mode))assert(phase&(1<<mod(indices[t-15]-(t-15),12)))
     if(phase&&!(phase&(phase-1))&&['fixed','bank','slew'].includes(mode)){
      rec.uniquePhase++
      if(!(phase&(1<<mod(indices[t-15]-(t-15),12))))rec.wrongPhase++
     }
     if(!pair){assert(fail>=0&&fail<=deadline);rec.blocked++}
     else if(exit===null)rec.ambiguous++
     else if(exit===truth)rec.correct++
     else {
      rec.wrong++
      if(rec.wrong===1)errors.push({condition,loss,mode,seed,t,deadline,exit,truth,fail})
     }
    }
    if(valid){
     assert.equal(rec.wrong+rec.conflicts+rec.wrongPhase,0)
    }
    assert.equal(rec.correct+rec.wrong+rec.ambiguous+rec.blocked,rec.heard)
    results.push(rec)
   }
  }
 }
}
const summary=[]
for(const condition of conditions)for(const loss of [0,10])for(const mode of modes){
 const group=results.filter(r=>r.condition===condition&&r.loss===loss&&r.mode===mode)
 const row={condition,loss,mode}
 for(const name of Object.keys(group[0]).slice(4))row[name]=group.reduce((s,r)=>s+r[name],0)
 summary.push(row)
}
{
 const sync=summary.filter(r=>r.condition==='sync'&&r.mode==='calibrated')
 assert.deepEqual(sync.map(r=>[r.heard,r.correct]),[[30909,28383],[27852,22618]])
}
function save(name,data){
 const path=new URL(name+'.csv',import.meta.url)
 const bytes=[Object.keys(data[0]),...data.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(path,bytes)
 else assert(readFileSync(path,'utf8').replaceAll('\r\n','\n')===bytes,name+' differs')
}
console.table(summary)
save('results',results);save('summary',summary);save('first_errors',errors)
}
