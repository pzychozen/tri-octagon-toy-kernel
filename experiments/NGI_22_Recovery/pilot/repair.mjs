// Run from experiments/NGI_22 next to the pinned NGI 18 observer.
import {read,simulate,az,dist} from '../../NGI_18_Encounter/observer.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const N=5000,D=15,ABC=[0,1,2],mod=x=>(x+3)%3
// Local sensor only. The environment extracts a change on this tick,
// before the observer is subject to erasures or incorrect reports.
function sense(frames){
 let lo=1,hi=1
 return frames.map(f=>{
   const change=lo!==f.lower||hi!==f.upper
   lo=f.lower;hi=f.upper
   if(!f.inReach)return null
   assert.equal(f.Z.side,f.t%2?1:-1)
   return {angle:f.Z.angle,flip:+change}
 })
}
function loss(seed){
 let x=(seed+217081)>>>0
 return Array.from({length:N},()=>((x=(Math.imul(1664525,x)+1013904223)>>>0)/4294967296)<.25)
}
function observe(s,mask,trial){
 return s.map((r,t)=>{
   if(!r)return null
   const hit=mask[t],nearest=mod(Math.floor((r.angle-30+1e-10)/120))
   if(trial==='drop'&&hit)return null
   const pins=ABC.filter(j=>dist(r.angle,az(j))<=82+1e-9)
   const raw=trial==='unread'&&hit?-1:trial==='extra'&&hit?1:r.flip
   // Unreadable means both bits possible. With false positives only,
   // an asserted transition is uncertain, a reported hold is reliable.
   const bit=trial==='extra'&&raw===1?-1:raw
   return {nearest,pins,bit,raw}
 })
}
// At a scheduled end, u is the potential arrival pin from the flight
// 15 ticks ago, j the launch now. Symbol 3 means no respective flight.
// q is the sign just BEFORE the encounter. Signs start unknown.
function choices(o,mayMiss,start){
 let mask=0
 for(let q=0;q<2;q++)for(let u=0;u<=3;u++)for(let j=0;j<=3;j++){
   if(start&&u!==3)continue
   const flip=+(j!==3&&j===u)
   if(o){
     if(j!==o.nearest||!o.pins.includes(u)||o.bit>=0&&flip!==o.bit)continue
   }else if(!mayMiss&&flip)continue
   mask|=1<<(16*q+4*u+j)
 }
 return mask
}
const pre=[0,0],post=[0,0],src=[0,0,0,0],incoming=[0,0,0,0],dest=[0,0,0,0],change=[0,0]
for(let x=0;x<32;x++){
 const q=x>>4,u=(x>>2)&3,j=x&3,b=1<<x,c=+(j===u&&j!==3)
 const p=q^c,d=j===3?3:mod(j-(2*p-1))
 pre[q]|=b;post[p]|=b;src[j]|=b;change[c]|=b;incoming[u]|=b;dest[d]|=b
}
function unique(m,v){
 let out=-1
 for(let i=0;i<v.length;i++)if(m&v[i]){if(out>=0)return -1;out=i}
 return out
}
// Incremental propagation on a 31-frame ring. A link is either the same
// pole two ticks later, or the pin a flight delivers 15 ticks later.
function listener(mayMiss){
 const states=new Int32Array(31),queue=[]
 let first=0,t=-1
 function narrow(i,j,from,to){
   if(j<first||j>t)return
   const z=states[i%31],p=j%31
   let ok=0
   for(let x=0;x<from.length;x++)if(z&from[x])ok|=to[x]
   const m=states[p]&ok
   if(m!==states[p]){
     if(!m)throw Error('Contradictory sensor model')
     states[p]=m;queue.push(j)
   }
 }
 function push(o){
   t++;first=Math.max(0,t-30)
   states[t%31]=choices(o,mayMiss,t<D)
   queue.push(t)
   // Include the two older neighbors so both messages are sent even
   // when the new evidence leaves their previously stored states intact.
   if(t>=2)queue.push(t-2)
   if(t>=D)queue.push(t-D)
   while(queue.length){
     const i=queue.pop()
     narrow(i,i-2,pre,post);narrow(i,i+2,post,pre)
     narrow(i,i-D,incoming,dest);narrow(i,i+D,dest,incoming)
   }
 }
 function possible(i,v){
    assert(i>=first&&i<=t)
    return unique(states[i%31],v)
 }
 return {push,possible}
}
// Synthetic indistinguishable histories from the NGI 21 controls.
function witness(events,obs){
 const t=Array.from({length:46},(_,i)=>i),series={t}
 for(let j=0;j<3;j++)for(const field of ['mag','arg','Z_vec'])series[field+j]=t.map(()=>+(field==='mag'))
 for(const [i,s,a] of events){
    series.Z_vec0[i]=Math.cos(a*Math.PI/180);series.Z_vec1[i]=Math.sin(a*Math.PI/180);series.Z_vec2[i]=s
 }
 const {frames}=simulate(series,{origin:30})
 const sensor=sense(frames),data=observe(sensor,t.map(i=>obs==='drop'?i===15:true),obs)
 const l=listener(obs==='drop');let claim
 for(let i=0;i<t.length;i++){
   l.push(data[i])
   if(i===(obs==='drop'?45:30))claim=l.possible(obs==='drop'?15:0,src)
 }
 assert.equal(claim,-1)
 return {data,truth:frames[obs==='drop'?30:15].due.j,letters:frames.filter(f=>f.inReach).map(f=>f.due.dest)}
}
const a=witness([[0,-1,210],[15,1,40],[30,-1,210]],'drop')
const b=witness([[0,-1,210],[15,1,20],[30,-1,210]],'drop')
assert.deepEqual(a.letters,b.letters);assert.deepEqual(a.data,b.data);assert.notEqual(a.truth,b.truth)
const c=witness([[0,-1,210],[15,1,46]],'unread')
const d=witness([[0,-1,90],[15,1,46]],'unread')
assert.deepEqual(c.data,d.data);assert.notEqual(c.truth,d.truth)
console.log('Ambiguous histories: both controls passed')
// Short independent rule for comparison. Never infer a hold from silence.
function quick(view,t){
 const k=t-D
 const dest=o=>o.raw?o.nearest:o.pins.find(j=>j!==o.nearest)
 if(view[k])return view[k].nearest
 if(!view[k+2]||!view[t+2])return null
 let p=mod(view[k+2].nearest-dest(view[t+2]))
 if(view[k+2].raw)p=3-p
 return mod(dest(view[t])+p)
}
const margins=[0,2,4,8,15],risk=[]
function compare(seed,frames,view,decisions,predicts,res){
 const sorted=predicts.sort((x,y)=>x.age-y.age||x.t-y.t)
 for(const w of margins){
    const keep=sorted.slice(0,res['at'+w])
    const mistakes=keep.filter(item=>item.j!==frames[item.t].due.j).length
    const fixed=keep.filter(item=>decisions[item.t]<=w)
    const comparable=Object.keys(decisions).filter(i=>decisions[i]<=w).length
    assert.equal(comparable,keep.length)
    risk.push([seed,w,keep.length,mistakes,fixed.length])
 }
}
// Scoring layer only. No calls into the listener pass any hidden truth.
const out=[],sample=[]
const periods=[0,2,4,8,15]
function grade(seed,frames,S,style,trial,mask){
 const view=observe(S,mask,trial),l=listener(trial==='drop')
 const was=new Set(),decided=new Set()
 const res={seed,style,trial,seen:0,pairs:0,affected:0,found:0,delay:0,
  found0:0,found2:0,found15:0,found30:0,alarmWrong:0,unknown:0,
  at0:0,at2:0,at4:0,at8:0,at15:0,wrong:0,guessWrong:0,fixWrong:0,
  hiddenWrong:0,hiddenN:0,held:0,turned:0}
 const p=[1,1],r=[1,1],h=[0,0]
 const last=[-1e5,-1e5],est=[],times={},arrivals=[]
 res.two=0;res.twoMiss=0

 for(let t=0;t<N;t++){
   const now=view[t],old=view[t-D]
   l.push(now)
   if(t>=D&&old?.raw===1){
     const s=(t-D)%2
     p[s]*=-1;r[s]*=-1;h[s]*=-1
   }
   if(now){
     res.seen++
     const s=(t-D)%2,actual=frames[t].due.j
     // Known-start carry and overwrite baselines from NGI 21, plus
     // same overwrite starting unknown. Only used for comparison.
     const guessD=now.pins.length===1||now.raw===1?now.nearest:now.pins.find(j=>j!==now.nearest)
     res.guessWrong+=+(mod(guessD+p[s])!==actual)
     if(old){
       res.pairs++
       assert.equal(old.nearest,actual)
       const delta=mod(old.nearest-guessD)
       if(delta)h[s]=r[s]=delta===1?1:-1
     }
     res.fixWrong+=+((old?old.nearest:mod(guessD+r[s]))!==actual)
     if(old||h[s]){res.hiddenN++;res.hiddenWrong+=+((old?old.nearest:mod(guessD+h[s]))!==actual)}
   }
   if(t>=2&&view[t-2]&&trial==='drop'){
      const a=quick(view,t-2)
      if(a!==null){
        res.two++
        assert.equal(a,frames[t-2].due.j)
      }
   }
   if(now&&style==='iid'&&trial==='drop'){
      const z=(t-D)%2
      const dest=now.raw?now.nearest:now.pins.find(j=>j!==now.nearest)
      if(old)last[z]=t
      if(h[z])est.push({t,j:mod(dest+h[z]),age:t-last[z]})
   }
   for(let u=Math.max(0,t-15);u<=t;u++){
     if(!view[u]||decided.has(u))continue
     const j=l.possible(u-D,src)
     if(j<0)continue
     decided.add(u);times[u]=t-u
     if(j!==frames[u].due.j)res.wrong++
     for(let e of periods)if(t-u<=e)res['at'+e]++
   }
   // Detect a hidden reversal at a precise tick, resolve a known
   // contact whose transition was blank, or reject a forged flip.
   const bad=trial==='drop'?S[t]?.flip&&!now:trial==='unread'?now?.raw===-1:now?.raw===1&&S[t]?.flip===0
   if(bad)res.affected++
   for(let u=Math.max(0,t-30);u<=t;u++){
     if(was.has(u))continue
     if(trial==='drop'?!!view[u]:trial==='unread'?view[u]?.raw!==-1:view[u]?.raw!==1)continue
     const v=l.possible(u,change)
     if(v<0||trial==='drop'&&v===0||trial==='extra'&&v===1)continue
     was.add(u);arrivals.push(t-u)
     if(v!==(S[u]?.flip||0))res.alarmWrong++
     res.found++;res.delay+=t-u
     if(v)res.turned++;else res.held++
     for(let e of [0,2,15,30])if(t-u<=e)res['found'+e]++
     if(seed===15100&&style==='iid'&&trial==='drop'&&sample.length<4)
       sample.push([seed,u,t,u%2?'upper':'lower',frames[u].verdict])
   }
 }
 if(style==='iid'&&trial==='drop'){
    compare(seed,frames,view,times,est,res)
 }
 if(trial==='drop'){
   for(let i=2;i<N-2;i++){
    if(view[i]||!view[i-2]||!view[i+2]||!view[i-2+D]||!view[i+2+D])continue
    const m=o=>o.raw?o.nearest:o.pins.find(j=>j!==o.nearest)
    const p=x=>mod(view[x].nearest-m(view[x+D]))
    if((p(i-2)!==p(i+2))!==!!view[i+2].raw){
       assert(S[i]?.flip)
       res.twoMiss++
    }
   }
 }
 for(let i=0;i<=30;i++)res['w'+i]=arrivals.filter(x=>x===i).length
 res.unknown=res.seen-res.at15
 assert.equal(res.wrong+res.alarmWrong,0)
 assert(res.at0>=res.pairs&&res.found<=res.affected)
 out.push(res)
}
for(let lo of [15100,25100])for(let seed=lo;seed<lo+128;seed++){
 const {frames}=simulate(read(process.argv[2],seed).series,{origin:30})
 const S=sense(frames),m=loss(seed)
 const stamps=S.flatMap((r,t)=>r?[t]:[])
 const pick=stamps[(seed*32833)%stamps.length]
 const sets={iid:m,one:m.map((_,i)=>i===pick),burst:m.map((_,i)=>(i+seed)%48<12),upper:m.map((_,i)=>i%2===1)}
 for(const [style,mask] of Object.entries(sets)){
   for(const trial of ['drop','unread','extra'])grade(seed,frames,S,style,trial,mask)
 }
}
const header=Object.keys(out[0])
const csv=r=>[header,...r.map(o=>Object.values(o))].map(r=>r.join(',')).join('\n')+'\n'
writeFileSync('per-seed.csv',csv(out))
const summed=[]
for(const lo of [0,15100,25100]){
 for(const style of ['iid','one','burst','upper'])for(const trial of ['drop','unread','extra']){
   const group=out.filter(r=>r.style===style&&r.trial===trial&&(!lo||r.seed>=lo&&r.seed<lo+128))
   const x={seed:lo,style,trial}
   for(const key of header.slice(3))x[key]=group.reduce((s,r)=>s+r[key],0)
   summed.push(x)
 }
}
const first=summed[0]
assert.deepEqual([first.seen,first.pairs,first.guessWrong,first.fixWrong],[165335,71665,73746,26906])
writeFileSync('results.csv',csv(summed))
console.log(sample)
for(const w of margins){
  const rows=risk.filter(v=>v[1]===w),tot=j=>rows.reduce((s,r)=>s+r[j],0)
  console.log('Matched',w,tot(2),tot(3),tot(4))
}
writeFileSync('coverage.csv', ['seed,wait,count,fallbackWrong,sameDecisions',...risk.map(r=>r.join(','))].join('\n')+'\n')
// A single complete missing reading. The observer cannot see the truth below.
// Confirm the exact first tick when the change at 896 is forced.
{
 const frames=simulate(read(process.argv[2],15100).series,{origin:30}).frames
 const v=observe(sense(frames),loss(15100),'drop'),l=listener(true)
 const letter=x=>x.raw?x.nearest:x.pins.find(i=>i!==x.nearest)
 assert.equal(v[896],null)
 for(let i=0;i<=913;i++){
   l.push(v[i])
   if(i>=896)assert.equal(l.possible(896,change),i<913?-1:1)
 }
 assert.deepEqual([v[894].nearest,letter(v[909]),v[898].nearest,letter(v[913]),v[898].raw],[2,1,0,2,1])
 assert.equal(l.possible(896,src),-1)
 assert.equal(frames[896].verdict,'rejected')
 assert.equal(frames[896].flip,true)
 console.log('Seed 15100: hidden flip at 896 resolved at 913. Launch letter still open.')
}
