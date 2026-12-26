// NGI 26. Read only the NGI 25 trajectory and world generators.
import {scene,pair,episode,knock,full,mod,N,hit,blank,coin} from '../../NGI_25_Doubt/pilot/decide.mjs'
import {tape} from '../../NGI_24_Influence/pilot/listen.mjs'
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
const dir=process.argv[2]
const grid=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const csv=(name,rows)=>{
 const file=new URL(name+'.csv',import.meta.url)
 const body=[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file,body)
 else assert(readFileSync(file,'utf8').replaceAll('\r','')===body,'Changed '+name)
}
const policy={...knock(48),stop:'interval',mask:56}
const live=(e,a,t)=>!!(e.flags[t+e.D]^a)
function maskAt(L,t){
 let m=0
 for(let i=0;i<3;i++)if(t>=36+2*i&&L.pin[t-36-2*i]>=0)m|=1<<i
 return m
}
// A forced sign replacement is confined to a separate diagnostic replay.
// A flip is graded at the tick the return is heard.
function path(e,mode,donor,spare,force=-1,sign=1){
 const {D,L,Uexit,b,upperReach,replyOnly}=e
 const letters=blank(),rec=blank(),poles=blank(),upper=blank(),turn=new Uint8Array(N)
 const goals=blank(),act=new Int8Array(N),reward=new Uint8Array(N)
 let p=1,q=1,extra=spare,last=-1e6,paid=-1e6,word=7,decision=-1,witness=-1
 if(!replyOnly)for(let m=0;m<D;m++)if(Uexit[m]>=0)letters[m]=mod(Uexit[m]-1)
 for(let t=b;t<N;t+=2){
    const j=L.pin[t],d=rec[t]=hit(L,t,t<D?-1:letters[t-D])
    if(d>=0){
       if(d===j)p=-p
       last=t;word&=maskAt(L,t)
       if(!word&&witness<0)witness=t
    }
    if(t===force)p=sign
    poles[t]=p
    const k=goals[t]=j<0?-1:mod(j-p)
    if(j>=0){
       if(t-last<=24)act[t]=1
       else if(t-paid>=48){
          if(!word&&decision<0)decision=t
          if(word||extra){act[t]=1;paid=t;if(!word)extra=false}
       }
    }
    const m=t+D
    if(m>=N)continue
    const u=Uexit[m],z=t+2*D
    if(!live(e,mode,t)){
       letters[m]=donor.tape[m];q=donor.qpost[m]
    }else{
       if(act[t]&&u===k){q=-q;turn[m]=1}
       if(u>=0&&(!replyOnly||(act[t]&&(upperReach[m]&(1<<k)))))letters[m]=mod(u-q)
    }
    upper[m]=q
    if(turn[m]&&z<N&&hit(L,z,letters[m])>=0)reward[z]=1
 }
 const total=reward.reduce((a,b)=>a+b)
 if(force<0){
   const ref=episode(e,mode,{...policy,extra:+spare},donor)
   assert.deepEqual(act,ref.acts);assert.deepEqual(rec,ref.heard)
   assert.equal(total,ref.log.effects);assert.equal(witness,ref.log.witness)
 }
 return {act,rec,poles,upper,letters,reward,goals,turn,total,decision,witness}
}
const interval=(seq,start,end)=>seq.subarray(start,Math.min(N,end+1)).reduce((s,v)=>s+v,0)
const examples=[]
for(const [s,D,b,mode,start,original,withRetry] of [[115100,20,1,0,783,30,100],[175132,19,0,1,366,62,13]]){
 const e=scene(pair(s,dir),s,D,b,'free'),donor=episode(e,2,full)
 const fork=(...a)=>path(e,mode,donor,...a)
 const x=fork(false),y=fork(true),m=start+D,t=m+D
 assert.deepEqual([x.total,y.total,x.decision,y.decision,x.upper[m],y.upper[m],x.rec[t],y.rec[t]],[original,withRetry,start,start,-1,1,2,0])
 // First lower decision whose outgoing action encounters playback, then
 // first tick whose heard letter comes from the tape. Restore one sign.
 let j=start
 while(j+2*D<N&&live(e,mode,j))j+=2
 let k=j
 while(k+2*D<N&&!live(e,mode,k))k+=2
 const r=j+2*D,z=r+40
 assert(z<k)
 const c=fork(true,z,x.poles[z]),d=fork(false,z,y.poles[z])
 for(const [a,g] of [[x,c],[y,d]]){
   for(const key of ['act','rec','poles','reward','goals'])assert.deepEqual(a[key].subarray(z),g[key].subarray(z))
 }
 let observations=0
 for(let a=r;a<k+2*D;a+=2){
    assert.equal(x.rec[a],y.rec[a]);assert.equal(x.poles[a],-y.poles[a])
    observations+=+(x.rec[a]>=0)
 }
 console.log('diagnostic',s,{start,pin:e.L.pin[start],pole:x.poles[start],last:x.rec.lastIndexOf(0,start),nextPin:e.L.pin[t],
   playbackBegins:r,swap:z,nextLiveReturn:k+2*D,observations,atSwap:[x.poles[z],y.poles[z]],totals:[x.total,y.total,c.total,d.total]})
 for(const h of [40,120,480,N-start-1]){
    const val=a=>interval(a.reward,start+1,start+h)
    const hear=a=>a.rec.subarray(start+1,start+h+1).filter(d=>d>=0).length
    const changed=Array.from(x.rec.subarray(start+1,start+h+1)).filter((d,i)=>d!==y.rec[start+i+1]).length
    examples.push({seed:s,h,stop:val(x),retry:val(y),change:val(y)-val(x),heardStop:hear(x),heardRetry:hear(y),different:changed})
 }
}
csv('two',examples)
// Same intervention at the first retry after the mask empties on new pairs.
function batches(base,foreign,visit){
 for(let s=base;s<base+128;s++){
    const T=pair(s,dir),alt=foreign?tape(s+20000,0,dir):null
    for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
       const g=scene(T,s,D,b,calendar)
       for(const replyOnly of [false,true]){
          const e={...g,replyOnly}
          const donor=episode(foreign?{...e,L:alt}:e,2,full)
          for(const mode of [0,1])visit(e,mode,donor)
       }
    }
 }
}
function post(e,mode,donor){
 const {D,b,calendar,seed,L}=e
 const fork=(...a)=>path(e,mode,donor,...a)
 const x=fork(false),s=x.decision
 const row={seed,D,b,calendar,reply:+e.replyOnly,mode,empty:x.witness,offer:s}
 if(s<0)return null
 const y=fork(true)
 assert.equal(y.decision,s)
 for(const h of [40,120,480]){
    row['gain'+h]=s+h<N?interval(y.reward,s+1,s+h)-interval(x.reward,s+1,s+h):''
    let dc=0,changed=0
    for(let a=s+2;a<=s+h&&a<N;a+=2){
       changed+=+(x.rec[a]!==y.rec[a]);dc+=(y.rec[a]>=0)-(x.rec[a]>=0)
    }
    row['changed'+h]=s+h<N?changed:''
    row['heard'+h]=s+h<N?dc:''
 }
 row.gain=y.total-x.total
 row.net100=100*row.gain-2-interval(y.act,s,N)+interval(x.act,s,N)
 let j=s
 while(j+2*D<N&&live(e,mode,j))j+=2
 let k=j
 while(k+2*D<N&&!live(e,mode,k))k+=2
 const r=j+2*D,z=r+40
 row.comparable=+(live(e,mode,s)&&z<k&&k+2*D<N)
 row.opposite=0;row.futureGain=0;row.exchanged=0
 if(row.comparable){
   const opposite=x.poles[z]!==y.poles[z]
   for(let t=r;t<k+2*D;t+=2){
      assert.equal(x.rec[t],y.rec[t])
      assert.equal(x.poles[t]!==y.poles[t],opposite)
   }
   row.opposite=+opposite
   row.futureGain=interval(y.reward,z,N)-interval(x.reward,z,N)
   if(!opposite){
      for(const key of ['act','rec','poles','reward','goals'])assert.deepEqual(x[key].subarray(z),y[key].subarray(z))
   }else{
      const c=fork(true,z,x.poles[z]),d=fork(false,z,y.poles[z])
      for(const [a,g] of [[x,c],[y,d]]){
        for(const key of ['act','rec','poles','reward','goals'])assert.deepEqual(a[key].subarray(z),g[key].subarray(z))
      }
      row.exchanged=1
   }
 }
 return row
}
const forks=[]
batches(235100,false,(e,mode,donor)=>{
 const r=post(e,mode,donor);if(r){assert(!e.replyOnly);forks.push(r)}
})
csv('forks',forks)
console.log('fresh offers',forks.length)
// One scored reopening per standardized history. Nominate the first quiet
// offer after 192 (a 192-tick observation period), even without any exclusion.
// Eligibility prefix does not depend on assignment. Standard 48-tick retries
// before nomination, no further discretionary retry afterwards.
function trial(e,mode,donor,selected){
 const {L,b,D,seed,calendar,replyOnly}=e
 const u=episode(e,mode,knock(48),donor)
 let p=1,word=7,last=-1e6,s=-1,n=0,hits=0,runs=0,still=0,prev=-1,hitTime=-1e6
 let prePaid=0
 for(let t=b;t<N;t+=2){
   const j=L.pin[t],d=u.heard[t]
   if(d>=0){
      p=d===j?-p:p
      last=t;word&=maskAt(L,t)
      if(d===prev)still++
      prev=d;runs+=+(t-hitTime===2);hitTime=t;hits++
   }
   if(j>=0){n++}
   if(u.acts[t]&&t-last>24){
      if(t>=192){s=t;break}
      prePaid++
   }
 }
 if(s<0||s+480>=N)return null
 const feat={n,hits,runs,still,word,phase:s%12,age:Math.min(5000,s-last),local:L.pin[s],aim:mod(L.pin[s]-p),p,prePaid}
 const play=(a)=>{
    // Prefix through s-2. Use a single exogenous choice. Simulate from s,
    // with no paid retry after this action through the end of the episode.
    const launches=new Int8Array(N);launches.set(u.acts.subarray(0,s))
    const rec=blank(),paidEffect=new Uint8Array(N),out=blank()
    out.set(u.tape.subarray(0,s+D))
    let sign=p,q=u.qpost[s+D-2],recent=last
    for(let t=s;t<N;t+=2){
       const d=rec[t]=hit(L,t,out[t-D]),j=L.pin[t]
       if(d>=0){if(j===d)sign=-sign;recent=t}
       if(t===s)assert(d<0)
       const send=launches[t]=t===s?a:+(j>=0&&t-recent<=24)
       const m=t+D,k=mod(j-sign),arrival=m+D
       if(m>=N)continue
       if(!live(e,mode,t)){q=donor.qpost[m];out[m]=donor.tape[m];continue}
       const l=e.Uexit[m],flip=send&&l===k
       if(flip)q=-q
       if(l>=0&&(!replyOnly||send&&(e.upperReach[m]&(1<<k))))out[m]=mod(l-q)
       if(flip&&arrival<N&&hit(L,arrival,out[m])>=0)paidEffect[arrival]=1
    }
    const ref=episode(e,mode,{kind:'plan'},donor,launches)
    assert.deepEqual(ref.heard.subarray(s),rec.subarray(s))
    const obj={all:ref.log.effects,fees:ref.log.launch+2*(prePaid+a)}
    // Local feedback only. Contacts weighted equally. No timing, grader
    // or counterfactual label is needed to compute these features.
    for(const w of [40,120,480]){
       let contacts=0,same=0,due=0,flips=0
       for(let t=s+2;t<=s+w;t+=2)if(rec[t]>=0){
          contacts++;same+=+(rec[t]===feat.aim);flips+=+(rec[t]===L.pin[t])
          if(t-s>=36&&t-s<=40)due=1
       }
       obj['c'+w]=contacts;obj['f'+w]=flips;obj['a'+w]=same
       obj['r'+w]=interval(paidEffect,s+1,s+w)
       obj.due=due
    }
    return {obj,rec,tail:interval(paidEffect,s+1,N)}
 }
 const x=play(0),y=play(1)
 assert.equal(y.obj.all-x.obj.all,y.tail-x.tail)
 for(let t=s;t<s+2*D;t+=2)assert.equal(x.rec[t],y.rec[t])
 const result={s,...feat,selected}
 for(const key of Object.keys(x.obj)){
    result['x'+key]=x.obj[key];result['y'+key]=y.obj[key]
 }
 for(const w of [40,120,480]){
   let diff=0
   for(let t=s+2;t<=s+w;t+=2)diff+=+(x.rec[t]!==y.rec[t])
   result['letters'+w]=diff
 }
 return result
}
for(const [label,base,foreign] of [['train',75100,false],['tune',95100,false],['test',235100,false],['other',235100,true]]){
 const trials=[]
 batches(base,foreign,(e,mode,donor)=>{
    const {seed,D,calendar,b,replyOnly}=e
    const a=+(coin(seed,D,b,mode+2*(+replyOnly)+4*(calendar==='paired'),676)<.5)
    const z=trial(e,mode,donor,a)
    if(z)trials.push({seed,D,calendar,b,reply:+replyOnly,mode,...z})
 })
 console.log(label,trials.length);csv(label,trials)
}
// Change one later live/playback boundary. Both surrounding epochs must
// remain in [300,700]. Native trajectories, openings and donor stay fixed.
const twins=[]
for(const [s,D,b,mode,start] of [[115100,20,1,0,783],[175132,19,0,1,366]]){
 const e=scene(pair(s,dir),s,D,b,'free'),donor=episode(e,2,full)
 const obs=m=>[0,1].map(extra=>episode(m,mode,{...policy,extra},donor))
 const a=obs(e),gain=v=>v[1].log.effects-v[0].log.effects
 const edges=grid(N,t=>t).filter(t=>!t||e.flags[t]!==e.flags[t-1])
 console.log(s,edges)
 for(let i=1;i<edges.length-1;i++){
   const lo=edges[i-1],at=edges[i],hi=edges[i+1]
   for(let d=Math.max(lo+300,hi-700,start+481);d<=Math.min(lo+700,hi-300);d++){
      if(Math.min(d,at)<=start+480||d===at)continue
      const flags=e.flags.slice()
      flags.fill(e.flags[at-1],lo,d);flags.fill(e.flags[at],d,hi)
      const v=obs({...e,flags})
      for(let j=0;j<2;j++)for(const k of ['acts','heard','qpost','tape'])
           assert.deepEqual(v[j][k].subarray(0,start+481),a[j][k].subarray(0,start+481))
      twins.push({s,at,d,delta:d-at,old:gain(a),stop:v[0].log.effects,retry:v[1].log.effects,gain:gain(v),net100:v[1].log.net100-v[0].log.net100})
   }
 }
 const list=twins.filter(x=>x.s===s),op=list.filter(x=>x.old*x.gain<0)
 console.log(s,list.length,op.length,op.sort((a,b)=>Math.abs(a.delta)-Math.abs(b.delta))[0],
  Math.min(...list.map(x=>x.gain)),Math.max(...list.map(x=>x.gain)))
}
csv('twins',twins)
// Search single changed upper gate realizations, after both 480-tick windows.
// The paired donor is regenerated under the same changed opening.
const gates=[]
for(const [s,D,b,mode,start] of [[115100,20,1,0,783],[175132,19,0,1,366]]){
 const e=scene(pair(s,dir),s,D,b,'free')
 const obs=m=>{
   const donor=episode(m,2,full)
   return [0,1].map(extra=>episode(m,mode,{...policy,extra},donor))
 }
 const a=obs(e),gain=v=>v[1].log.effects-v[0].log.effects
 for(let i=start+481;i<N-D;i++){
   if(e.Uexit[i]<0)continue
   const Uexit=e.Uexit.slice()
   Uexit[i]=-1
   const v=obs({...e,Uexit})
   for(let j=0;j<2;j++)for(const k of ['acts','heard','qpost','tape'])
        assert.deepEqual(v[j][k].subarray(0,start+481),a[j][k].subarray(0,start+481))
   gates.push({s,at:i,old:gain(a),stop:v[0].log.effects,retry:v[1].log.effects,gain:gain(v),net100:v[1].log.net100-v[0].log.net100})
 }
 const list=gates.filter(x=>x.s===s),op=list.filter(x=>x.old*x.gain<0)
 console.log(s,list.length,op.length,op[0],op[op.length-1],
  Math.min(...list.map(x=>x.gain)),Math.max(...list.map(x=>x.gain)))
}
csv('gates',gates)
// Fixed tape and upper pole history. Erase one item in transit during
// playback. Hold the rest of the donor fixed, including its outgoing signs.
const erased=[]
for(const [s,D,b,mode,start] of [[115100,20,1,0,783],[175132,19,0,1,366]]){
 const e=scene(pair(s,dir),s,D,b,'free'),donor=episode(e,2,full)
 const obs=o=>[false,true].map(a=>path(e,mode,o,a))
 const a=obs(donor),gain=v=>v[1].total-v[0].total
 for(let i=start+481;i<N-D;i++){
    if((e.flags[i]^mode)||donor.tape[i]<0||a[0].rec[i+D]<0)continue
    const tape=donor.tape.slice();tape[i]=-1
    const v=obs({...donor,tape})
    for(let j=0;j<2;j++)for(const k of ['act','rec','poles','reward'])
       assert.deepEqual(v[j][k].subarray(0,i+D),a[j][k].subarray(0,i+D))
    const next=i+D+42
    const swap=+(next<N&&[0,1].every(j=>['poles','reward','act','rec','goals'].every(k=>v[j][k].subarray(next).every((x,r)=>x===a[1-j][k][next+r]))))
    erased.push({s,at:i,arrival:i+D,pin:e.L.pin[i+D],letter:donor.tape[i],old:gain(a),stop:v[0].total,retry:v[1].total,gain:gain(v),swap})
 }
 const list=erased.filter(x=>x.s===s),op=list.filter(x=>x.old*x.gain<0)
 console.log('erase',s,list.length,op.length,op[0],op[op.length-1])
}
csv('erase',erased)
{
 const s=115100,D=20,t=1293,m=t-D,e=scene(pair(s,dir),s,D,1,'free'),donor=episode(e,2,full)
 assert.equal(donor.tape[m],0);assert.equal(e.flags[m],0)
 const edits=[]
 for(const extra of [0,1]){
    const tape=donor.tape.slice();tape[m]=2
    const x=path(e,0,donor,extra),y=path(e,0,{...donor,tape},extra)
    const repaired=path(e,0,{...donor,tape},extra,t,x.poles[t])
    assert.deepEqual(x.rec.subarray(0,t),y.rec.subarray(0,t))
    assert.equal(y.rec[t],2);assert.equal(e.L.pin[t],0)
    assert.equal(x.poles[t],-y.poles[t])
    assert.deepEqual(x.act,y.act)
    assert.deepEqual(x.reward,repaired.reward)
    assert.deepEqual(x.rec.subarray(t+1),repaired.rec.subarray(t+1))
    assert.deepEqual([x.total,y.total],extra?[100,27]:[30,103])
    const first=k=>y[k].findIndex((v,i)=>i>t&&v!==x[k][i])
    edits.push({extra,old:x.total,changed:y.total,repair:repaired.total,
      firstDifferentLetterAfter:first('rec'),firstDifferentGradeAfter:first('reward')})
 }
 csv('single',edits);console.log(edits)
}
