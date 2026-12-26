// NGI 22. Only lower observations enter a reader; upper marks stay in grade().
import {read,simulate,dist,az} from '../../NGI_18_Encounter/observer.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const L=15, deg=Math.PI/180, J=[0,1,2], F=Array.from({length:12},(_,i)=>i)
const mod=(n,k=3)=>((n%k)+k)%k
const angles=J.map(j=>[Math.cos(az(j)*deg),Math.sin(az(j)*deg)])
const diff=(u,v)=>u.map((x,i)=>x-v[i])
const directions=angles.map(u=>angles.map(v=>[...diff(u,v),0]))
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const macro=F.map(i=>{
 const theta=i*Math.PI/6,sgn=Math.sign(Math.cos(3*(theta-.244)))
 return [sgn*Math.cos(theta),sgn*Math.sin(theta),sgn]
})
// Signed areas of the normalized labelled triad. Reconstruct the same quantities
// on its conjugate by changing the sign. A common complex turn cancels.
function areas(w){
  const area=(i,j)=>.5*(w[2*i]*w[2*j+1]-w[2*i+1]*w[2*j])
  return [area(1,2),area(2,0),area(0,1)]
}
function turn(w,a){
 const c=Math.cos(a),s=Math.sin(a)
 return w.map((x,i)=>x*c+(i%2?w[i-1]:-w[i+1])*s)
}
const mirror=w=>w.map((x,i)=>i%2?-x:x)
const readMirror=(w,a)=>areas(turn(mirror(w),a)).map(x=>-x)
// Seek a point C + r M in a closed cone. Work with the rescaled equivalent
// (1-u) C + u M, 0 <= u <= 1. Relax each normalized half-space by eps,
// retaining both sides of ties and even the two unattainable endpoints.
function possible(C,M,planes,eps=1e-12){
 let lo=0,hi=1
 for(const plane of planes){
   const a=dot(C,plane)+eps,b=dot(M,plane)+eps
   if(a<0&&b<0)return false
   if(a<0)lo=Math.max(lo,-a/(b-a))
   if(b<0)hi=Math.min(hi,a/(a-b))
 }
 return lo<=hi+1e-14
}
const UP=[0,0,1],DOWN=[0,0,-1]
const sector=J.map(j=>[UP,...directions[j]])
function ray(a){
 const c=Math.cos(a*deg),s=Math.sin(a*deg)
 return [DOWN,[c,s,0],[s,-c,0],[-s,c,0]]
}
function hear(sensor){
 const {bearing,change}=sensor
 const near=mod(Math.floor((bearing-30+1e-10)/120))
 return change?near:J.find(j=>near!==j&&dist(bearing,az(j))<=82+1e-9)??near
}
function launchSet(C,d,t,offsets){
 return J.filter(j=>j!==d&&offsets.some(x=>possible(C,macro[mod(t-L+x,12)],sector[j])))
}
const sole=xs=>xs.length===1?xs[0]:null
export function listener(mode){
 let offsets=mode==='registered'||mode==='turned'||mode==='direct'?[0]:mode==='stale'?[1]:F
 let prior=null
 return (sensor,t)=>{
   const d=hear(sensor),a=mod(37*t+19,360)*deg
   const C=mode==='pins'||!sensor.packet?null:mode==='direct'?areas(sensor.packet):readMirror(sensor.packet,mode==='turned'?a:0)
   if(mode==='calibrated'||mode==='both'||mode==='accepted'||mode==='pinOnly'||mode==='shifted'){
      // Compare the known lower bearing with the normalized current local
      // signature. Update registration only on the lower side.
      const planes=mode==='pinOnly'?[DOWN,...directions[mod(Math.floor((sensor.bearing-30+1e-10)/120))]]:ray(sensor.bearing),u=areas(sensor.local)
      offsets=offsets.filter(x=>possible(u,macro[mod(t+x,12)],planes))
      assert(offsets.length>0)
   }
   if(mode==='packet'||mode==='both'){
      offsets=offsets.filter(x=>launchSet(C,d,t,[x]).length)
      assert(offsets.length>0)
   }
   const candidates=C===null?J.filter(x=>x!==d):launchSet(C,d,t,offsets)
   const j=sole(candidates),post=j===null?null:mod(j-d)===1?1:-1
   const flip=prior&&prior.t===t-2&&prior.post!==null&&post!==null?prior.post!==post:null
   prior={t,post}
   return {j,d,post,flip,n:offsets.length,conflict:!candidates.length}
 }
}
function lower(f,omega){
 if(!f.inReach||f.Z.side!==-1)return null
 // Packet is exactly the usual normalized 047 payload, including when rejected.
 // No source record, upper bearing, signs, route, flight id or global phase.
 return {bearing:f.Z.angle,change:f.flip,packet:f.due.payload,local:omega}
}
const rows=[],witness=[]
const arms=['pins','unknown','calibrated','registered','turned','direct','packet','both','accepted','pinOnly','shifted','stale']
function grade(seed){
 const {series,omega}=read(process.argv[2],seed)
 const {frames}=simulate(series,{origin:30})
 const listeners=arms.map(listener)
 const stats=arms.map(mode=>({seed,mode,heard:0,exits:0,wrong:0,decline:0,rejectedExits:0,upperFlips:0,flips:0,holds:0,wrongTurn:0,unique:0,conflict:0}))
 for(const f of frames){
    const t=f.t,k=t-L
    if(f.Z.side===1&&f.flip)for(const r of stats)r.upperFlips++
    const obs=lower(f,omega[t])
    if(!obs)continue
    const answers=listeners.map((read,i)=>read(arms[i]==='accepted'&&f.verdict!=='received'?{...obs,packet:null}:obs,arms[i]==='shifted'?t+mod(seed,12):t))
    assert.deepEqual(answers[2],answers[10])
    assert.deepEqual(answers[3],answers[4])
    assert.deepEqual(answers[3],answers[5])
    const upper=frames[k]
    for(const [i,h] of answers.entries()){
      const r=stats[i];r.heard++
      assert(h.d===f.due.dest&&upper.Z.side===1)
      if(h.n===1)r.unique++
      if(h.conflict)r.conflict++
      if(h.j===null)r.decline++
      else if(h.j!==f.due.j||h.post!==upper.upper)r.wrong++
      else {r.exits++;r.rejectedExits+=+(f.verdict==='rejected')}
      if(h.flip!==null){
         if(h.flip!==upper.flip)r.wrongTurn++
         else if(h.flip)r.flips++
         else r.holds++
      }
      if(r.mode==='calibrated'&&h.flip&&witness.length<12){
         witness.push({seed,lowerTick:t,arrival:h.d,inferredUpperTick:k,inferredExit:h.j,upperPost:h.post,upperFlip:+h.flip,checked:+upper.flip,rejectedUpper:+(upper.verdict==='rejected')})
      }
    }
 }
 for(const r of stats){
    if(r.mode!=='stale'){assert.equal(r.wrong,0);assert.equal(r.wrongTurn,0);assert.equal(r.conflict,0)}
    rows.push(r)
 }
}
// Complete indistinguishability at the level of an observer with the 047
// routing law and instantaneous Z readout. This is a constructed geometry test,
// not a claim that two entire native recurrences give these exact recordings.
function ambiguous(kappa){
 const t=Array.from({length:62},(_,i)=>i),series={t}
 for(const j of J)for(const field of ['mag','arg','Z_vec'])series[field+j]=t.map(()=>+(field==='mag'))
 for(const i of [12,42]){
    series.Z_vec0[i]=Math.cos(az(1)*deg);series.Z_vec1[i]=Math.sin(az(1)*deg);series.Z_vec2[i]=-1
 }
 const v=[1,0,0,2,-.5,-1],w=v.map(x=>x/Math.hypot(...v)),k=27,theta=Math.PI/2
 const z=.618*kappa/(1+kappa)*Math.cos(3*(theta-.244))*Math.exp(-.577*.02*k)
 const C=areas(w)
 for(const j of J){
   series['Z_vec'+j][k]=kappa**2*C[j]+z*[0,1,1][j]
   series['mag'+j][k]=kappa*Math.hypot(w[2*j],w[2*j+1])
   series['arg'+j][k]=Math.atan2(w[2*j+1],w[2*j])
 }
 const {frames}=simulate(series,{origin:30})
 const views=frames.map(f=>lower(f,[1,0,1,0,1,0].map(x=>x/Math.sqrt(3))))
 assert.equal(views.filter(Boolean).length,1)
 const answer=listener('registered')(views[42],42)
 assert.equal(answer.j,null)
 return {views,j:frames[k].out.j,flip:frames[k].flip,bearing:frames[k].Z.angle}
}
if(import.meta.main){
const a=ambiguous(2),b=ambiguous(4)
assert.deepEqual(a.views,b.views)
assert.deepEqual([a.j,a.flip,b.j,b.flip],[2,false,0,true])
console.log('Same lower input, upper angles',a.bearing,b.bearing)
for(const start of [15100,25100])for(let seed=start;seed<start+128;seed++)grade(seed)
function save(name,rs){
 const keys=Object.keys(rs[0])
 const csv=[keys,...rs.map(r=>keys.map(k=>r[k]))].map(x=>x.join(',')).join('\n')+'\n'
 const path=new URL(name+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(path,csv)
 else assert.equal(readFileSync(path,'utf8').replaceAll('\r',''),csv)
}
const totals=[]
for(const start of [15100,25100,0])for(const mode of arms){
 const rr=rows.filter(x=>x.mode===mode&&(!start||x.seed>=start&&x.seed<start+128))
 const total={start,mode}
 for(const name of Object.keys(rr[0]).slice(2))total[name]=rr.reduce((s,r)=>s+r[name],0)
 totals.push(total)
}
console.table(totals.slice(-arms.length));console.log(witness.slice(0,2))
save('mirror',rows);save('summary',totals);save('witness',witness)
}
