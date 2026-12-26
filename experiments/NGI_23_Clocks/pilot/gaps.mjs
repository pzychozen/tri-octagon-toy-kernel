// NGI 23. Route observer, tests, masks and grader. No write to model or Lab.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {read,simulate} from '../../NGI_18_Encounter/observer.mjs'
import {listener} from '../../NGI_22_Recovery/mirror/mirror.mjs'
import {listen,mod} from '../../NGI_22_Recovery/lower.mjs'
import {reconstruct} from './inverse.mjs'
const N=5000,S=16,W=[0,2,14],bits=x=>x?1+bits(x&(x-1)):0
const rows=m=>m*0x1111&65535 // select destination columns
const spread=Array.from({length:16},(_,m)=>[0,1,2,3].reduce((r,i)=>r|((m>>i&1)*15<<(4*i)),0))
const src=m=>+(!!(m&15))|2*!!(m&240)|4*!!(m&3840)|8*!!(m&61440)
const dst=m=>(m|m>>4|m>>8|m>>12)&15
const sg=b=>b?1:-1
const single=m=>m===1?0:m===2?1:-1
// Bit 4*i+j represents the edge i -> j, low state bit = lower plus, high = upper plus.
let LF=0,HF=0
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 const e=1<<(4*i+j)
 if((i^j)&1)LF|=e
 if((i^j)&2)HF|=e
}
const split=(m,f)=>+(!!(m&~f))|2*!!(m&f)
const cache=new Map()
function edge(t,a,b,ref=false){
 const stage=t<=30?0:t<46?1:2
 const key=1000*stage+10000*(+ref)+100*(a?1+a.j*2+(ref?+(a.rel===1):+a.turn):0)+(b?1+4*b.d+(b.exit??3):0)
 if(cache.has(key))return cache.get(key)
 let z=0,h=0
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
   const f=!!((i^j)&1),g=!!((i^j)&2)
   if(!stage&&g)continue
   if(ref?f:a?f!==a.turn:f&&stage<2)continue
   const pin=b?mod(b.d+sg(j&2)):null
   if(b?.exit!=null&&b.exit!==pin)continue
   if(a&&b){
     const u=mod(a.j-sg(j&1)*(ref?a.rel:1))
     if((u===pin)!==g)continue
   }
   const bit=1<<(4*i+j)
   if(!a&&f)h|=bit
   else z|=bit
 }
 const pair=[z,h]
 cache.set(key,pair)
 return pair
}
// Only a sanitized stream of surviving observations is passed here.
// 'any' permits an unseen turn on every silence. 'once' permits at most one.
// 'trust' assumes none. 'link' has an extra local relative pole measurement.
function stream(obs,rule='any',waits=W){
 const ref=rule==='link',once=rule==='once',out=waits.map(()=>new Uint16Array(obs.length))
 const Z=new Uint16Array(obs.length),H=new Uint16Array(obs.length)
 let v=15,w=15,fail=-1
 for(let t=S;t<obs.length;t+=2){
   const [z,h]=edge(t,obs[t-30],obs[t],ref)
   if(once){
     Z[t]=z&spread[v]
     H[t]=(z&spread[w])|(h&spread[v])
     v=dst(Z[t]);w=dst(H[t])
   }else{
     const m=rule==='trust'?z:z|h
     Z[t]=m&spread[v];v=w=dst(Z[t])
   }
   if(!w&&fail<0)fail=t
   if(!obs[t]&&(ref||rule==='trust'||t<46||obs[t-30]))continue
   for(let r=0;r<waits.length;r++){
     let a=15,b=15
     // Calculate support at t only using observations up through t+wait.
     for(let u=Math.min(obs.length-2,t+waits[r]);u>t;u-=2){
       const [q,k]=edge(u,obs[u-30],obs[u],ref)
       if(once){
         b=src((q&rows(b))|(k&rows(a)))
         a=src(q&rows(a))
       }else a=src((rule==='trust'?q:q|k)&rows(a))
     }
     out[r][t]=once?((Z[t]&rows(b))|(H[t]&rows(a))):Z[t]&rows(a)
   }
 }
 return {out,fail}
}
// One independent brute-force cross-check. Explicit hidden letters and
// transmitted pins are enumerated on short random tapes. No bitset DP here.
function exhaustive(tape,cap){
 const edges=new Uint16Array(tape.length)
 function walk(t,l,p,spent,path){
   if(t>=tape.length){
      for(const [k,e] of path)edges[k]|=e
      return
   }
   const a=tape[t-30],b=tape[t]
   for(const flipped of a?[a.turn]:t>=46&&spent<cap?[false,true]:[false]){
      const L=flipped?-l:l
      const send=t<=30?[null]:a?[mod(a.j-L)]:flipped?[0,1,2]:[null,0,1,2]
      const seen=new Set()
      for(const u of send)for(const pin of b?[0,1,2]:[null,0,1,2]){
         const P=pin!=null&&pin===u?-p:p
         if(b&&(mod(pin-P)!==b.d||b.exit!=null&&pin!==b.exit))continue
         if(seen.has(P))continue
         seen.add(P)
         const idx=(lo,hi)=>+(lo>0)+2*(hi>0)
         walk(t+2,L,P,spent+(!a&&flipped?1:0),[...path,[t,1<<(4*idx(l,p)+idx(L,P))]])
      }
   }
 }
 for(const l of [-1,1])for(const p of [-1,1])walk(S,l,p,0,[])
 return edges
}
function rnd(s,i){
 let x=Math.imul(s,0x9e3779b1)^Math.imul(i+1,0x85ebca6b)
 x=Math.imul(x^(x>>>16),0x7feb352d);x=Math.imul(x^(x>>>15),0x846ca68b)
 return ((x^(x>>>16))>>>0)/4294967296
}
function tests(){
 // NGI 22's C and A witness. Known lower B, unresolved exit, both transitions.
 const z=Array(44).fill(null)
 z[42]={turn:true,j:1,d:1,exit:null}
 for(const rule of ['trust','any','once']){
   const m=stream(z,rule).out[2][42]
   assert.equal(split(m,HF),3);assert.equal(split(m,rows(12)),3)
 }
 let checked=0
 for(let trial=1;trial<=64;trial++){
    const tape=Array(52).fill(null)
    for(let t=16;t<tape.length;t+=2)if(rnd(trial,3*t)<.72){
       const j=Math.floor(3*rnd(trial,3*t+1)),d=rnd(trial,3*t+2)<.6?j:mod(j+1)
       tape[t]={j,d,turn:d===j,exit:rnd(trial,t+799)<.12?mod(d+1):null}
    }
    for(const [rule,cap] of [['trust',0],['once',1],['any',Infinity]]){
       const full=exhaustive(tape,cap),r=stream(tape,rule,[50]).out[0]
       for(let t=S;t<tape.length;t+=2)if(tape[t]||t>=46&&!tape[t-30]&&cap){
          assert.equal(r[t],full[t]);checked++
       }
    }
 }
 console.log('Enumerated checks',checked)
}
function experiment(folder,seed,other){
 const A=read(folder,seed),series={...A.series}
 if(other){
    const B=read(folder,other)
    for(const key of Object.keys(series))if(key!=='t')
      series[key]=series[key].map((v,t)=>t%2?B.series[key][t]:v)
 }
 const {frames}=simulate(series,{origin:30})
 for(const f of frames)assert.equal(f.g.mask,f.t%2?2:1)
 const events=frames.filter(f=>!(f.t%2)&&f.inReach)
 const eligible=events.filter(f=>f.t<=N-12)
 const start=eligible[Math.floor(rnd(seed,90001)*eligible.length)]?.t??-1
 return {events,frames,start,omega:A.omega,original:A.series}
}
function erase(kind,t,seed,start){
 if(kind==='clean')return false
 const len={one:2,burst:6,turn:12}[kind]
 if(len)return start>=0&&t>=start&&t<start+len
 return rnd(seed,t)<Number(kind)/100
}
function decode(signals,access){
 const scan=listener('calibrated'),obs=Array(N).fill(null)
 let rel=1
 for(const {bearing,change,t,packet,local,different} of signals){
   const a=listen(bearing,change)
   const answer=scan({bearing,change,packet,local},t)
   assert(!answer.conflict&&a.d===answer.d)
   // Only 'link' uses this additional bit, never a true absolute sign.
   if(different)rel=-rel
   obs[t]={...a,exit:answer.j,...(access?{rel}:{})}
 }
 return obs
}
// For each maximal gap bounded by contacts r and e, estimate the parity
// on the OPEN interval (r,e). The last row allowed is e+30+wait.
function between(obs,zero,future){
 const estimates=[]
 let r=-1
 for(let e=S;e+30<N;e+=2)if(obs[e]){
   if(r>=S&&e-r>2){
     const left=single(split(zero[r+30],rows(10)))
     const right=single(split(future[e+30],rows(10)))
     const odd=(left<0||right<0)?-1:left^right^(+obs[e].turn)
     estimates.push({r,e,odd})
   }
   r=e
 }
 return estimates
}
function evaluateGaps(z,obs,out,ans,frames){
 for(const {r,e,odd} of between(obs,out[0],ans)){
   z.gaps++
   let count=0,n=0
   for(let i=r+2;i<e;i+=2){
      count+=+frames[i].flip
      n+=+frames[i].inReach
   }
   if(odd!==-1){assert.equal(odd,count%2);z.answered++}
   if(!n)continue
   z.lossGaps++
   z.missingInGaps+=n
   z.oddTruth+=count%2
   if(odd===-1)continue
   if(odd===1)z.oddFound++
   else z.evenFound++
   if(odd&&e-r>4)z.multiOdd++
   if(z.wait===14&&z.arm==='raw'&&z.kind==='turn'&&odd===1&&examples.length<12)
     examples.push([z.group,z.seed,r,e,e+44,odd,count,n])
 }
}
const witness=[],records=[],delays=[],examples=[]
function grade(exp,group,seed,kind,arm,low,rule,obs){
 const {events,frames}=exp,heard=low.length
 const {out,fail}=stream(obs,rule)
 if(rule!=='trust'||kind==='clean')assert.equal(fail,-1)
 for(let h=0;h<W.length;h++){
   const wait=W[h],ans=out[h]
   const z={group,seed,kind,arm,rule,wait,eligible:events.length,heard,correct:0,wrong:0,declines:0,flips:0,holds:0,badCall:0,
    conflicts:+(fail>=0),width:0,singlePair:0,erasedTurns:0,inRange:0,located:0,badAlarm:0,restored:0,paid:0,
    gaps:0,answered:0,lossGaps:0,missingInGaps:0,oddTruth:0,oddFound:0,evenFound:0,multiOdd:0}
   if(rule==='any')evaluateGaps(z,obs,out,ans,frames)
   let lost=-1
   for(let t=S;t<N;t+=2){
     const s=t-30,a=obs[t],m=ans[t],deadline=Math.min(N-2,t+wait)
     if(rule==='any'||rule==='once'){
       if(s>=16&&!obs[s]){
         const hidden=frames[s].flip
         if(hidden){z.inRange++;lost=s}
         assert(m)
         const v=split(m,LF)
         assert(v&(hidden?2:1))
         if(v===2){
           if(hidden)z.located++
           else z.badAlarm++
           if(h===2&&rule==='any'&&arm==='raw'&&kind==='one'&&witness.length<10)
              witness.push([group,seed,s,t,deadline,...out.map(arr=>split(arr[t],LF)),frames[s].verdict])
         }
       }
     }
     if(!a){
        if(frames[t].flip)z.erasedTurns++
        continue
     }
     z.paid+=deadline-t
     if(!m){
        assert(rule==='trust'&&fail>=0&&fail<=deadline)
        z.declines++
        continue
     }
     const post=dst(m),w=bits(post)
     z.width+=w
     if(w===1){
       z.singlePair++
       if(lost>=0){
         z.restored++
         delays.push([group,seed,kind,arm,rule,wait,lost,deadline-lost])
         lost=-1
       }
     }
     const p=single(split(m,rows(12))),g=single(split(m,HF))
     if(p<0)z.declines++
     else if(mod(a.d+sg(p))===frames[t].due.j)z.correct++
     else z.wrong++
     if(g>=0){
       if(g!==+frames[t-15].flip)z.badCall++
       else if(g)z.flips++
       else z.holds++
     }
     if(rule!=='trust'||kind==='clean'){
       assert.equal(frames[t].due.dest,a.d)
       if(rule!=='link'){
          // The actual joint transition must still be supported.
          const lo=u=>u<0?1:+(frames[u].lower===1)
          const up=u=>u<0?1:+(frames[u].upper===1)
          const edgeID=4*(lo(s-2)+2*up(t-17))+lo(s)+2*up(t-15)
          assert(m&(1<<edgeID))
       }
       assert(!z.wrong&&!z.badCall&&!z.badAlarm)
     }
   }
   assert.equal(z.correct+z.wrong+z.declines,heard)
   records.push(z)
 }
}
const csv=(file,keys,arr)=>writeFileSync(file,[keys,...arr].map(a=>a.join(',')).join('\n')+'\n')
// The inverse and the direct same-pin identity are separate diagnostics.
// They contribute no hints to the stream above.
function control(exp,obs,seed,kind,arm){
 const {frames,omega,original}=exp
 const c={seed,seen:0,correct:0,wrong:0,wait:0}
 let ties=0
 for(let t=S;t<N;t+=2){
    const b=obs[t],a=obs[t-30],prev=obs[t-2]
    if(!b)continue
    if(kind==='clean'&&arm==='raw'){
       const mag=Math.hypot(...[0,1,2].map(j=>original['mag'+j][t]))
       let j=reconstruct(omega[t],frames[t].Z.angle,t,'full',mag)
       if(j===b.d)j=null
       c.seen++
       if(j==null)c.wait++
       else if(j===frames[t].due.j)c.correct++
       else c.wrong++
    }
    if(a?.j===b.d&&prev?.exit!=null){
       // q is the pre-sign upstairs. It must equal the post-sign downstairs.
       const q=mod(prev.exit-prev.d)===1?1:-1
       assert.equal(q,frames[t-30].lower)
       ties++
    }
 }
 if(kind==='clean'&&arm==='raw')inversions.push(c)
 anchors.push({seed,kind,arm,ties})
}
function demo(obs,exp){
 const m=stream(obs,'any',[0,2]).out
 const pins=[1506,1510,1534,1536,1538,1540].map(i=>obs[i])
 assert.deepEqual(pins.map(r=>[r.j,r.d,r.exit]),[[0,0,1],[0,0,null],[0,2,1],[0,2,1],[0,0,1],[0,0,null]])
 assert(!obs[1508]&&obs[1510].turn)
 assert.deepEqual(m.map(a=>split(a[1538],LF)),[3,2])
 assert.equal(exp.frames[1508].verdict,'rejected')
 // Only two earlier local pin observations plus four returns suffice
 // once the mirror constraints are available. No data at 1508.
 const narrow=Array(N).fill(null)
 for(const t of [1506,1510,1534,1536,1538,1540])narrow[t]={...obs[t],exit:t<1534?null:obs[t].exit}
 assert.equal(split(stream(narrow,'any',[2]).out[0][1538],LF),2)
 console.log('Split witness confirmed at 1540')
}
const anchors=[],inversions=[]
export {experiment, erase, decode, stream, between, rnd, split, LF, HF, rows, single, dst, sg, mod, N, S, W, edge}
export function observe(exp, seed, kind='clean', arm='raw', access=false){
  const visible=exp.events.filter(f=>!erase(kind,f.t,seed,exp.start))
  const signals=visible.map((f,i)=>({
    t:f.t,bearing:f.Z.angle,change:f.flip,local:exp.omega[f.t],
    packet:arm==='raw'||f.verdict==='received'?f.due.payload:null,
    ...(access?{different:i>0&&f.lower!==visible[i-1].lower}:{})
  }))
  return {visible,signals,obs:decode(signals,access)}
}
// Scoring has access to the ledger only after the masks have been generated.
export function score(exp, obs, mask){
  const z={heard:0,correct:0,wrong:0,declines:0}
  for(let t=0;t<obs.length;t++)if(obs[t]){
    z.heard++
    const p=single(split(mask[t],rows(12)))
    if(p<0)z.declines++
    else if(mod(obs[t].d+sg(p))===exp.frames[t].due.j)z.correct++
    else z.wrong++
  }
  return z
}

if(import.meta.main){
tests()
const [folder,run='original',size='128']=process.argv.slice(2)
assert(folder&&['original','fresh','split'].includes(run))
assert(Number.isInteger(+size)&&+size>=1&&+size<=128)
const bases=run==='original'?[15100,25100]:run==='fresh'?[35100]:run==='split'?[35100]:[15100]
for(const base of bases)for(let seed=base;seed<base+(+size);seed++){
 const exp=experiment(folder,seed,run==='split'?seed+10000:0)
 for(const kind of ['clean','one','1','5','10','burst','turn']){
    const visible=exp.events.filter(f=>!erase(kind,f.t,seed,exp.start))
    for(const arm of ['raw','accepted']){
       const signals=visible.map((f,i)=>({
         t:f.t,bearing:f.Z.angle,change:f.flip,local:exp.omega[f.t],
         packet:arm==='raw'||f.verdict==='received'?f.due.payload:null
       }))
       const obs=decode(signals,false)
       const linked=signals.map((x,i)=>({...x,different:i>0&&visible[i].lower!==visible[i-1].lower}))
       const linkObs=decode(linked,true)
       control(exp,obs,seed,kind,arm)
       if(run==='split'&&seed===35101&&kind==='one'&&arm==='raw')demo(obs,exp)
       for(const rule of ['any','link','trust',...(kind==='one'?['once']:[])])
          grade(exp,run,seed,kind,arm,visible,rule,rule==='link'?linkObs:obs)
    }
 }
}
const keys=Object.keys(records[0])
csv(run+'.csv',keys,records.map(z=>Object.values(z)))
csv(run+'.time.csv',['group','seed','kind','arm','rule','wait','lostAt','elapsed'],delays)
csv(run+'.turn.csv',['group','seed','erased','row','deadline','now','two','fourteen','grade'],witness)
console.log(run,records.length,witness.slice(0,2))
csv(run+'.gap.csv',['group','seed','left','right','latest','odd','actualTurns','actualLost'],examples)

for(const [suffix,table] of [['inverse',inversions],['anchors',anchors]]){
   csv(run+'.'+suffix+'.csv',Object.keys(table[0]),table.map(q=>Object.values(q)))
}
const sum=(rs,k)=>rs.reduce((s,r)=>s+r[k],0)
const totals=[]
for(const key of new Set(records.map(r=>[r.kind,r.arm,r.rule,r.wait].join()))){
 const [kind,arm,rule,w]=key.split(','),wait=+w
 const matches=r=>r.kind===kind&&r.arm===arm&&r.wait===wait&&r.rule===rule
 const group=records.filter(matches),med=delays.filter(r=>r[2]===kind&&r[3]===arm&&r[4]===rule&&r[5]===wait).map(r=>r[7]).sort((x,y)=>x-y)
 const r={kind,arm,rule,wait}
 for(const k of keys.slice(6))r[k]=sum(group,k)
 assert.equal(med.length,r.restored)
 r.median=med.length?(med[(med.length-1)>>1]+med[med.length>>1])/2:''
 r.meanWidth=rule==='trust'&&r.conflicts?'':(r.width/r.heard).toFixed(4)
 totals.push(r)
 if(wait===14&&rule==='any')console.log(run,kind,arm,r.correct,r.heard,r.located,r.erasedTurns,r.oddFound+r.evenFound,r.lossGaps)
}
csv(run+'.summary.csv',Object.keys(totals[0]),totals.map(r=>Object.values(r)))
console.log('Full inverse',...['seen','correct','wrong','wait'].map(k=>sum(inversions,k)))
console.log('Same-pin anchors, clean',sum(anchors.filter(a=>a.kind==='clean'&&a.arm==='raw'),'ties'))
}
