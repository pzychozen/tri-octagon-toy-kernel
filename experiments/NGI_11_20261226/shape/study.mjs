// Paired grader. No truth or precision labels enter geometric updates.
import {rng,draw,forks,street} from '../../NGI_10_20261225/streets.mjs'
import {counts,price,zero,origin,learn,take,turn,choice,act,offset,inverse,fixed} from './bands.mjs'
import {writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const {abs,max,sqrt}=Math
const sweep=process.env.SHAPE_SWEEP==='1'
const reps=sweep?16:32,L=384,grid=8192
const generator=sweep?998731650:8940713
const policies=sweep?['moving','narrow','medium','wide','anchored','fixed','fixedProbe','skip','skipProbe']:['moving','anchored','fixed','fixedProbe','skip','skipProbe']
const score=()=>({visits:0,checks:0,bad:0,audits:0,paidProbes:0,extra:0,withheld:0,vetoed:0,helped:0,harmed:0,travel:0})
const init=name=>({name,arc:origin(),op:[zero(),zero()],s:score()})
const blocks=[],paths=[],summaries=[]
function step(p,ctx,r,u,borrow){
 const {name,arc,s}=p,{n,x}=ctx,z=offset(x,n)
 const edges=arc[n],state=take(edges,z)
 const adaptive=!name.startsWith('skip')&&!name.startsWith('fixed')
 const reach=name==='narrow'?1.5:name==='medium'?3:name==='wide'?12:6
 const staticBuy=name.startsWith('fixed')?fixed(x,n):false
 const visit=adaptive?choice(n,edges,z,u,reach):null
 const audit=adaptive?visit.audit:name.endsWith('Probe')&&borrow.audit
 const wanted=adaptive?state:staticBuy
 const buy=audit?(adaptive?visit.buy:borrow.buy):wanted
 const route=act(r.a,x,buy,buy?r.cue:null)
 const y=+(r.good===route||r.both)
 if(audit&&adaptive){
   const a=edges[0],b=edges[1]
   turn(edges,z,buy,y,name==='anchored',reach)
   s.travel+=abs(a-edges[0])+abs(b-edges[1])
 }
 // Costs and outcomes below are grader-only.
 s.visits++;s.audits+=audit;s.paidProbes+=audit&&buy;s.checks+=buy
 s.extra+=buy&&!wanted;s.withheld+=audit&&!buy;s.vetoed+=!buy&&wanted
 s.bad+=!!r.good&&!y
 if(buy&&r.good&&route!==act(r.a,x,false,null)){
   s.helped+=y;s.harmed+=1-y
 }
 return {audit,buy,route,y}
}
function snapshot(kind,h,b,p){
 const {name,s,arc}=p
 const row={kind,h,block:b,policy:name,...s,cost:s.bad+price*s.checks}
 for(const n of counts){
   const [l,r]=arc[n]
   row['c'+n]=(l+r)/2;row['w'+n]=r-l
 }
 blocks.push(row)
 p.s=score()
}
function runStreet(h){
 const policiesHere=policies.map(init),rand=rng((sweep?719912870:32098641)+4093*h)
 for(const [b,acc] of [.95,.70,.95].entries()){
   for(let j=0;j<L;j++){
     const w=draw(generator,h*3*L+b*L+j),fork=forks[Math.floor(4*rand())]
     for(const p of policiesHere)p.op=[zero(),zero()]
     for(const e of w.events){
       const r=street(e,fork,acc),u=rand()
       let borrow
       for(const p of policiesHere){
         const q=p.op[e.k],v=step(p,q,r,u,borrow)
         learn(q,r.a,v.route,v.y)
         if(p.name==='moving')borrow=v
       }
     }
   }
   for(const p of policiesHere)snapshot('street',h,b,p)
 }
}
// Designed challenge with fresh *presented* angles. There is no requirement
// for a stream of test inputs to be reachable as one ordinary trajectory.
const fixture=[[.95,0],[.63,0],[.95,2.5],[.95,-2.5],[.55,0]]
function instrument(h){
 const policiesHere=policies.map(init),rand=rng((sweep?77350842:290457931)+3171*h)
 for(const [b,[acc,mu]] of fixture.entries()){
   for(let i=0;i<grid;i++){
     for(const n of counts){
       // Uniform probe inputs on the central 17 degrees of each quadrant.
       const z=17*rand()-8.5,x=inverse(z,n),a=rand()<.5?1:-1
       const d=a*(x>=0?1:-1),pd=.50+.45*Math.min(1,((z-mu)/6)**2)
       const good=rand()<pd?d:-d,cue=rand()<acc?good:-good
       const r={a,good,cue,both:false},u=rand()
       let borrow
       for(const p of policiesHere){
         const v=step(p,{x,n},r,u,borrow)
         if(p.name==='moving')borrow=v
       }
     }
     if(i%256===255){
       const z={h,b,i:i+1}
       for(const n of counts){
         const [l,r]=policiesHere[0].arc[n]
         z['l'+n]=l;z['r'+n]=r
       }
       paths.push(z)
     }
   }
   for(const p of policiesHere)snapshot('fixture',h,b,p)
 }
}
for(let h=0;h<reps;h++){instrument(h);runStreet(h)}
const sum=a=>a.reduce((x,y)=>x+y,0),mean=a=>sum(a)/a.length
const se=a=>{const mu=mean(a);return sqrt(sum(a.map(x=>(x-mu)**2))/(a.length*(a.length-1)))}
for(const kind of ['fixture','street']){
 for(let b=0;b<(kind==='fixture'?5:3);b++){
   for(const policy of policies){
     const rows=blocks.filter(z=>z.kind===kind&&z.block===b)
     const chosen=rows.filter(z=>z.policy===policy)
     assert.equal(chosen.length,reps)
     const r={kind,b,policy,historiesPerStream:kind==='street'?L:0}
     for(const key of [...Object.keys(score()),'cost'])r[key]=sum(chosen.map(z=>z[key]))
     for(const n of counts)for(const mode of ['c','w']){
       const k=mode+n,a=chosen.map(z=>z[k])
       r[k]=mean(a);r[k+'se']=se(a)
     }
     for(const base of ['fixed','anchored','fixedProbe','skip']){
       const ref=rows.filter(x=>x.policy===base)
       const paired=chosen.map((v,h)=>(v.cost-ref[h].cost)/(kind==='street'?L:3*grid))
       r['vs'+base]=mean(paired);r['se'+base]=se(paired)
     }
     assert.equal(r.audits,r.withheld+r.paidProbes)
     summaries.push(r)
   }
 }
}
function emit(name,rows){
 const columns=Object.keys(rows[0])
 const data=[columns.join(','),...rows.map(r=>columns.map(k=>typeof r[k]==='number'?+r[k].toFixed(9):r[k]).join(','))].join('\n')+'\n'
 if(process.env.SHAPE_VERIFY)assert.equal(readFileSync(name,'utf8'),data,name)
 else writeFileSync(name,data)
}
if(sweep){emit('sensitivity.csv',summaries);emit('sensitivity_streams.csv',blocks)}
else{emit('streams.csv',blocks);emit('summary.csv',summaries);emit('paths.csv',paths)}
console.log('Shape',process.env.SHAPE_VERIFY?'replayed':'saved',summaries.length,'conditions')
for(const row of summaries.filter(r=>r.policy==='moving')){
 const {kind,b,c0,w0,c2,w2,c3,w3,vsfixed,sefixed,vsanchored}=row
 console.log(kind,b,...[c0,w0,c2,w2,c3,w3,vsfixed,sefixed,vsanchored].map(z=>z.toFixed(3)))
}
