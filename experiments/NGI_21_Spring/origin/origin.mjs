// NGI 21. Decode sources from the two local arrival sensors, no departure data.
// States at k=t-15 are post-contact. The only ground-truth launch is in grade().
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,simulate,dist,az} from '../../NGI_18_Encounter/observer.mjs'

const folder=process.argv[2],L=15,J=[0,1,2],P=[-1,1],mod=x=>(x+3)%3
const pin=(side,j)=>(side===1?'U':'L')+'ABC'[j]
const letter=a=>a===null?'':'ABC'[a]
const unique=s=>s.size===1?[...s][0]:null
const signDiff=(a,b)=>{assert.notEqual(a,b);return mod(a-b)===1?1:-1}
const preset=()=>({1:1,'-1':1})
function save(name,rows){
 const keys=Object.keys(rows[0])
 const s=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(a=>a.join(',')).join('\n')+'\n'
 const where=new URL(name+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(where,s)
 else assert.equal(readFileSync(where,'utf8').replaceAll('\r',''),s)
}

// The contact pulse, signed end and unrounded bearing are local. Sample only
// whether that end changed. No arrival letter, trajectory or direction field.
function readContact(side,angle,changed){
 const pins=J.filter(j=>dist(angle,az(j))<=82+1e-9)
 const nearest=(Math.floor((angle-90+60+1e-10)/120)+3)%3
 assert(pins.includes(nearest))
 assert([1,2].includes(pins.length))
 const d=pins.length===1||changed?nearest:pins.find(j=>j!==nearest)
 return {side,nearest,d,changed,angle}
}
function observe(frames){
 const signs=preset()
 return frames.map(f=>{
   if(!f.inReach)return null
   const s=f.Z.side,p=s===1?f.upper:f.lower
   const a=readContact(s,f.Z.angle,p!==signs[s])
   signs[s]=p
   return a
 })
}
function marks(sensor){
 return sensor.map(a=>a?{side:a.side,d:a.d}:null)
}

// A pulse at k implies that the new launch at k used its nearest letter.
// The sign only changes at a measured encounter. Advance that history at
// delay L. Optional bootstrap when neither initial polarity is known.
function invert(sensor,known){
 const poles=known?preset():{1:null,'-1':null}
 return sensor.map((now,t)=>{
   const past=sensor[t-L]
   if(past?.changed && poles[past.side]!==null)poles[past.side]*=-1
   if(!now)return null
   const s=-now.side
   if(past)assert.equal(s,past.side)
   let acquired=false
   if(!known&&past){
      const inferred=signDiff(past.nearest,now.d)
      if(poles[s]===null)acquired=true
      else assert.equal(poles[s],inferred)
      poles[s]=inferred
   }
   const p=poles[s]
   return {t:t-L,side:s,j:p===null?null:mod(now.d+p),p,acquired}
 })
}
// Current sign without rewinding. The opposite end's sign at time t is available
// only when observing both ends. An optional delay shifts that reading.
function stale(sensor,lag){
 const poles=preset()
 return sensor.map((a,t)=>{
    const b=sensor[t-lag]
    if(b?.changed)poles[b.side]*=-1
    return a?mod(a.d+poles[-a.side]):null
 })
}

// Time and observed arrival letters ONLY. No angles and no pole transitions.
// Relaxed support graph: if the return at k+L is absent, do not infer a
// reason. This can keep spurious possibilities but never excludes truth.
function letters(str,known){
 const result=Array.from(str,a=>a?{now:null,later:null}:null)
 for(const side of P){
   const steps=[]
   let before=new Set(known?[1]:P)
   for(let k=0;k+L<str.length;k++){
     const a=str[k]?.side===side?str[k].d:null
     const d=str[k+L]?.side===-side?str[k+L].d:null
     if(a===null&&d===null)continue
     const edges=[]
     for(const p of before)for(const q of P){
        const j=d===null?null:mod(d+q)
        if(a===null?p!==q:d!==null&&((a===j)!==(p!==q)))continue
        edges.push({p,q,j})
     }
     assert(edges.length)
     before=new Set(edges.map(e=>e.q))
     if(d!==null)result[k+L].now=unique(new Set(edges.map(e=>e.j)))
     steps.push({k,d,edges})
   }
   // Retrospective control only, using later arrivals too.
   let firstConstraint=Infinity
   for(const {k,d,edges} of steps.reverse()){
     const viable=edges.filter(e=>before.has(e.q))
     assert(viable.length)
     if(d!==null){
        const r=result[k+L]
        r.later=unique(new Set(viable.map(e=>e.j)))
        if(r.now===null)assert.equal(r.later!==null,Number.isFinite(firstConstraint))
        r.wait=r.now===null?firstConstraint-k:0
     }
     const a=str[k]?.side===side?str[k].d:null
     if(a!==null&&d!==a)firstConstraint=d===null?Infinity:k
     before=new Set(viable.map(e=>e.p))
   }
 }
 return result
}

const records=[],lossRows=[],witness=[]
function grade(seed,frames){
 const sensor=observe(frames),truthLetters=marks(sensor)
 const delayed=invert(sensor,true),boot=invert(sensor,false),current=stale(sensor,0)
 const only=letters(truthLetters,true),blind=letters(truthLetters,false)
 const late1=stale(sensor,16),late2=stale(sensor,13)
 const fields={seed,n:0,fromParity:0,rejected:0,twoHits:0,fromUnknown:0,calibrations:0,wrongCurrent:0,
    wrongEarly:0,wrongLate:0,letters:0,lettersOffline:0,blind:0,blindOffline:0,letters15:0,letters30:0,letters60:0,blind15:0,blind30:0,blind60:0,retroBoot:0}
 const anchored=new Set(boot.filter(v=>v?.acquired).map(v=>v.side))
 // Infer each initial sign from its first two-contact calibration and replay
 // the earlier part only as a noncausal control.
 const parity=preset(),initial={1:null,'-1':null}
 for(const [t,v] of boot.entries()){
   const b=sensor[t-L];if(b?.changed)parity[b.side]*=-1
   if(v?.acquired)initial[v.side]=v.p*parity[v.side]
 }
 const retro={...initial},seen=boot.map((v,t)=>{
   const b=sensor[t-L]
   if(b?.changed&&retro[b.side]!==null)retro[b.side]*=-1
   return v&&retro[v.side]!==null?mod(sensor[t].d+retro[v.side]):null
 })
 for(const [t,a] of sensor.entries())if(a){
   const target=frames[t].due,h=delayed[t]
   assert.deepEqual([a.d,h.t,h.side,h.j,-h.p],[target.dest,target.t,target.side,target.j,target.spin])
   const j=target.j
   if(anchored.has(h.side)){assert.equal(j,seen[t]);fields.retroBoot++}
   for(const H of [15,30,60]){
      fields['letters'+H]+=+(only[t].wait<=H)
      fields['blind'+H]+=+(blind[t].wait<=H)
   }
   fields.n++;fields.fromParity++
   if(frames[t].verdict==='rejected')fields.rejected++
   const past=sensor[t-L]
   if(past){assert.equal(past.nearest,j);fields.twoHits++}
   if(boot[t].acquired)fields.calibrations++
   if(boot[t].j!==null){fields.fromUnknown++;assert.equal(boot[t].j,j)}
   fields.wrongCurrent+=+(current[t]!==j)
   fields.wrongEarly+=+(late1[t]!==j)
   fields.wrongLate+=+(late2[t]!==j)
   for(const [name,v] of Object.entries({letters:only[t].now,lettersOffline:only[t].later,blind:blind[t].now,blindOffline:blind[t].later})){
      if(v!==null){assert.equal(v,j);fields[name]++}
   }
   if(seed===24){
      witness.push({seed,t,angle:a.angle,nearest:letter(a.nearest),changed:+a.changed,arrival:pin(a.side,a.d),verdict:frames[t].verdict,
       launch:h.t,sawContactAtLaunch:+!!past,reconstructedPole:h.p,source:pin(h.side,j),usingCurrent:pin(h.side,current[t]),
       lettersOnline:letter(only[t].now),lettersOffline:letter(only[t].later)})
   }
 }
 records.push(fields)
 // Drop the complete prior observation together. Naive parity assumes that a
 // missing event never happened. The conservative rule only uses past links.
 let x=(seed+217081)>>>0
 const u=sensor.map(()=>((x=(Math.imul(1664525,x)+1013904223)>>>0)/4294967296))
 for(const rate of [.1,.25,.5]){
   const retained=sensor.map((a,t)=>u[t]<rate?null:a),naive=invert(retained,true)
   const r={seed,rate,contacts:fields.n,seen:0,naiveCorrect:0,naiveWrong:0,linked:0,decline:0}
   for(const [t,a] of retained.entries())if(a){
      const j=frames[t].due.j;r.seen++
      if(naive[t].j===j)r.naiveCorrect++;else r.naiveWrong++
      const past=retained[t-L]
      if(past){r.linked++;assert.equal(past.nearest,j)}else r.decline++
   }
   lossRows.push(r)
 }
}

// Two explicitly chosen Z recordings through the real Exchange observer.
// This is a geometry-level construction, never a claim of two native runs.
function counterexample(angle){
 const t=Array.from({length:46},(_,i)=>i),series={t}
 for(let j=0;j<3;j++)for(const field of ['mag','arg','Z_vec'])series[field+j]=t.map(()=>+(field==='mag'))
 for(const [i,end,bearing] of [[0,-1,210],[15,1,angle],[30,-1,210]]){
    series.Z_vec0[i]=Math.cos(bearing*Math.PI/180);series.Z_vec1[i]=Math.sin(bearing*Math.PI/180);series.Z_vec2[i]=end
 }
 const {frames}=simulate(series,{origin:30})
 const records=observe(frames)
 return {code:marks(records),source:frames[30].due.j,angles:records[30].angle,
    changed:records[30].changed,sign:frames[30].lower,history:records}
}
const a=counterexample(40),b=counterexample(20)
assert.deepEqual(a.code,b.code)
assert.deepEqual(a.code.filter(Boolean),[{side:1,d:0},{side:-1,d:1}])
assert.deepEqual([a.source,b.source],[0,2])
assert.deepEqual(a.history[30],b.history[30])
assert.equal(letters(a.code,true)[30].later,null)

for(const seed of [24,...[15100,25100].flatMap(lo=>Array.from({length:128},(_,i)=>i+lo))]){
 const {frames}=simulate(read(folder,seed).series,{origin:30})
 grade(seed,frames)
}
const total=(rows)=>Object.fromEntries(Object.keys(rows[0]).filter(k=>k!=='seed'&&k!=='rate').map(k=>[k,rows.reduce((v,r)=>v+r[k],0)]))
for(const lo of [15100,25100,1]){
 const take=rows=>rows.filter(r=>r.seed!==24&&(lo===1||r.seed>=lo&&r.seed<lo+128))
 const result=total(take(records))
 console.log(lo,result)
 if(lo===1)assert.deepEqual([result.n,result.fromParity,result.twoHits,result.fromUnknown,result.letters,result.letters15,result.lettersOffline],[220844,220844,128022,195972,24434,176563,177568])
 for(const rate of [.1,.25,.5])console.log(rate,total(take(lossRows).filter(r=>r.rate===rate)))
}
save('source',records);save('sensor-loss',lossRows);save('seed24',witness)
