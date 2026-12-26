
// NGI 09. Supply a trusted toy checkout and NGI 08 Return_trip.html.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const root=resolve(process.argv[2],'notebook')
const lab=n=>import(pathToFileURL(resolve(root,'TriOcta_Lab/web',n+'.js')).href)
const {portalPhysics:P}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {receiverPair,startRows,rngFor}=await lab('portal-mirror')
const {panelMap,readPanels}=await lab('portal-panel')
const {frame}=await lab('cube-math')
const geo=JSON.parse(readFileSync(resolve(root,'043_Monster_Cube/geometry.json')))
const map=panelMap(frame({vertices:geo.shell,faces:geo.faces}))
const {PI,atan2,sin,cos,acos,min,max,abs,sqrt}=Math,D=PI/180
const wrap=t=>atan2(sin(t),cos(t)),gap=(x,y)=>abs(wrap(x-y))
const html=readFileSync(process.argv[3],'utf8')
const data=JSON.parse(html.match(/^const data=(.*)$/m)[1])
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
const perm=(x,p)=>p.map(k=>x[k])
const phi=([a,b,c])=>atan2(sqrt(3)*(c-b),b+c-2*a)
const period=([a,b,c])=>2*(a+b+c)/3
const tri=Object.entries(data.turns).map(([i,t])=>({j:+i,v:t.counts,truth:+i*7.2*D,record:t}))
let total=0,literal=0,different=0
for(const [i,rows] of Object.entries(data.fixed))for(const [k,row] of rows.entries()){
 total++
 if(row.grant&&row.heard!==abs(+i)){if(k<4)literal++;else different++}
}
for(const {v,record} of tri){
 assert(abs(period(v)-record.T)<1e-12)
 assert(gap(phi(v),2*record.k*record.sign*D)<1e-10)
}
// Reconstruct the NGI 08 categories from its reported utility ledger.
for(const [name,v,f,c,u] of [['trust',2661,112,0,-6185],['all',2210,0,7586,692.8],
   ['screen',2210,0,2743,1661.4],['learn',2243,15,1826,1024.8],['margin',2236,12,1679,1215.2]]){
 const sub=Math.round((v-30*f-.2*c-u)/13)
 assert(Math.abs(v-13*sub-30*f-.2*c-u)<1e-8)
 console.log('ledger',name,{exact:v-sub,substituted:sub,failures:f})
}
const reference=data.turns['4'].counts,ref=4*7.2*D
function order(x){
 const a=perms.map(p=>[gap(phi(perm(x,p)),ref)/D,p]).sort((l,r)=>l[0]-r[0])
 return a[0][0]<15?a[0][1]:null
}
const result={stable:0,uncalibratedBad:0,switched:0,switchedBad:0,periodError:0,maxPhaseError:0}
for(const x of tri)for(const p of perms){
 const f=order(perm(reference,p))
 assert(!!f)
 const shuffled=perm(x.v,p)
 const correct=perm(shuffled,f)
 assert.deepEqual(correct,x.v)
 result.stable++
 result.periodError=max(result.periodError,abs(period(shuffled)-157.5))
 result.maxPhaseError=max(result.maxPhaseError,gap(phi(correct),x.truth)/D)
 result.uncalibratedBad+=+(gap(phi(shuffled),x.truth)>2*D)
 for(const p2 of perms)if(p2!==p){
   result.switched++
   result.switchedBad+=+(gap(phi(perm(perm(x.v,p2),f)),x.truth)>2*D)
 }
}
// Second diagnostic. Match two recorded sweeps with a known phase relation.
// This is offline pairing. The physical generator was not supplied.
const dual={pairs:0,stable:0,residualMax:0,changed:0,falseSafe:0,wrongPass:0}
for(const x of tri){
 const j=Math.round(wrap(2*x.truth+ref)/(7.2*D))
 const y=data.turns[j]
 if(!y)continue
 dual.pairs++
 const test=(a,b)=>perms.map(p=>{
  const t=phi(perm(a,p)),u=phi(perm(b,p))
  return {p,t,r:gap(u,2*t+ref)/D}
 }).sort((q,r)=>q.r-r.r)
 for(const p of perms){
   const a=perm(x.v,p)
   const [best,next]=test(a,perm(y.counts,p))
   assert(best.r<5&&next.r>45)
   assert.deepEqual(perm(a,best.p),x.v)
   dual.stable++;dual.residualMax=max(dual.residualMax,best.r)
   for(const p2 of perms)if(p2!==p){
     const [candidate]=test(a,perm(y.counts,p2))
     dual.changed++
     if(candidate.r<5){dual.falseSafe++;dual.wrongPass+=+(gap(candidate.t,x.truth)>2*D)}
   }
 }
}
console.log({turns:tri.length,total,literal,different,result,dual})
// Independent outcome experiment. The apparatus here is separate from 08's
// edit learner. No resource is presumed available inside the earlier clock.
function angle(pair){
 const observation=readPanels(pair,map)
 assert(observation.valid)
 const [a,b,c]=observation.powers
 return atan2(sqrt(3)*(b-c),2*a-b-c)
}
function move(pair,d){P.transform(pair[0],'turn',d)}
function tick(pair,n){
 for(const f of pair){
   for(let t=0;t<n;t++)free(f,'Z')
   assert.equal(f.m,0)
 }
}
function newPair(row,at){
 const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
 const c=[one,two]
 tick(c,128);move(c,wrap(at-angle(c)))
 return c
}
const clip=x=>min(1,max(-1,x)),eta=1/8
function learner(u,v){
 const a=newPair(u,PI/2),b=newPair(v,0)
 const theta=s=>wrap(angle(a)+s*angle(b))
 const read=s=>cos(theta(s))
 const wait=n=>{tick(a,n);tick(b,n)}
 function learn(s,outcome){
   const z=theta(s),target=(1-eta)*cos(z)+eta*outcome
   const delta=wrap(acos(clip(target))-z)
   move(a,delta/2);move(b,s*delta/2)
 }
 return {read,wait,learn}
}
const action=x=>x>.6+1e-12?1:x<-.6-1e-12?-1:0 // +1 accept, -1 keep, 0 check
const rates=[.05,.5,.95],n=64,N=9*n,init=startRows(98013,N*2)
const blank=()=>({n:0,ask:0,wrong:0,wrongAccept:0,sq:0})
const records={}
function score(policy,group,choice,y,p){
 const t=(records[policy]??={})[group]??=blank()
 t.n++;t.ask+=+(choice===0);t.wrong+=+(choice!==0&&choice!==y)
 t.wrongAccept+=+(choice===1&&y!==1)
 t.sq+=(p-(y===1?1:0))**2
}
let otherError=0,numError=0,policyDifferences=0,maxHold=0,retained=0
for(let h=0;h<N;h++){
 const r=rngFor(918721+h*11),prior=[rates[Math.floor(h/n)%3],rates[Math.floor(h/n/3)]]
 const initPair=()=>learner(init[2*h],init[2*h+1])
 const models={delayed:initPair(),askOnly:initPair(),audit:initPair()}
 const scalar={delayed:[0,0],askOnly:[0,0],audit:[0,0]}
 for(let stage=0;stage<2;stage++){
   for(let round=0;round<64;round++){
     const first=+(r()<.5)
     for(const k of [first,1-first]){
       const s=k===0?1:-1,extra=r()<.125
       const group=(stage?'after':'before')+(round<16?'Early':'Late')
       // All policies see the same signed source tag. No outcomes yet.
       const pending={}
       for(const [policy,m] of Object.entries(models)){
         const x=m.read(s)
         let choice=action(x)
         if(policy==='audit'&&extra)choice=0
         pending[policy]={x,choice}
       }
       for(const [policy,values] of Object.entries(scalar)){
         numError=max(numError,abs(values[k]-pending[policy].x))
         const pred=policy==='audit'&&extra?0:action(values[k])
         policyDifferences+=+(pred!==pending[policy].choice)
       }
       // External hidden consequence. It describes whether this proposed
       // reversal was desirable even if the policy held or declined.
       const y=r()<(stage?1-prior[k]:prior[k])?1:-1
       for(const [policy,m] of Object.entries(models)){
          const {choice,x}=pending[policy]
          for(const g of ['all',group])score(policy,g,choice,y,(1+x)/2)
          m.wait(4)
          const other=m.read(-s)
          if(policy==='delayed'||choice===0){
            m.learn(s,y)
            scalar[policy][k]=(1-eta)*scalar[policy][k]+eta*y
          }
          otherError=max(otherError,abs(other-m.read(-s)))
       }
       for(const g of ['all',group]){
         score('alwaysAsk',g,0,y,.5);score('alwaysTrust',g,1,y,1)
       }
     }
   }
   for(const m of Object.values(models)){
     const prev=[m.read(1),m.read(-1)]
     m.wait(4096)
     const loss=max(abs(m.read(1)-prev[0]),abs(m.read(-1)-prev[1]))
     maxHold=max(maxHold,loss);retained+=+(loss<1e-9)
   }
 }
}
for(const [policy,groups] of Object.entries(records))for(const [group,t] of Object.entries(groups)){
 if(!['all','afterEarly','afterLate'].includes(group))continue
 if(!['delayed','askOnly','audit'].includes(policy)&&group!=='all')continue
 const cost=(t.wrong+.2*t.ask)/t.n
 console.log(policy,group,JSON.stringify({...t,cost,brier:t.sq/t.n}))
}
console.log({otherError,numError,policyDifferences,maxHold,retained})

// Paired control with new seeds. Only source + may switch, time hidden.
// Both worlds see the same draws. The minus stream stays identical.
const counter={}
let divergences=0,compared=0,maxGap=0
const start=startRows(711042,2*N)
for(let h=0;h<N;h++){
 const rand=rngFor(4133697+h),at=48+Math.floor(33*rand())
 const prior=[rates[Math.floor(h/n)%3],rates[Math.floor(h/n/3)]]
 const make=()=>learner(start[2*h],start[2*h+1])
 const worlds={askOnly:[make(),make()],audit:[make(),make()]}
 for(let t=0;t<128;t++){
   const first=+(rand()<.5)
   for(const k of [first,1-first]){
     const s=k===0?1:-1,extra=rand()<.125
     const u=rand()
     for(const [policy,twins] of Object.entries(worlds)){
       const xs=twins.map(m=>m.read(s))
       const a=xs.map(x=>policy==='audit'&&extra?0:action(x))
       if(k===1){
         compared++
         divergences+=+(a[0]!==a[1])
         maxGap=max(maxGap,abs(xs[0]-xs[1]))
       }
       for(const w of [0,1]){
         const m=twins[w],flip=w===1&&k===0&&t>=at
         const y=u<(flip?1-prior[k]:prior[k])?1:-1
         if(k===0&&prior[0]!==.5&&t>=at&&t<at+48){
           const key=policy+(w?'_changed':'_stationary')+(t-at<16?'_first16':'_next32')
           const row=counter[key]??=blank()
           row.n++;row.ask+=+(a[w]===0);row.wrong+=+(a[w]!==0&&a[w]!==y)
         }
         m.wait(4)
         if(a[w]===0)m.learn(s,y)
       }
     }
   }
 }
}
console.log({compared,divergences,maxGap})
for(const [key,{n,ask,wrong}] of Object.entries(counter))
 console.log(key,{n,ask,wrong,cost:(wrong+.2*ask)/n})
assert(policyDifferences===0&&divergences===0&&maxHold<1e-9&&maxGap<1e-9)
