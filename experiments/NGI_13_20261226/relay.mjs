// Joined experiment. B0 participates in header, teaching, storage and payload.
// Neither original teacher nor event scores reach the deployment functions.
import assert from 'node:assert/strict'
import {orders,prepare,live,rules} from '../NGI_09_20261225/six/six.mjs'
import {link,springSignal} from '../NGI_07_20261225/gate/spring.mjs'
import {target} from '../../notebook/TriOcta_Lab/web/portal-math.js'
import {startAngle,mod,pattern,decode} from './orientation/receiver.mjs'
import {P,free,states,avg,best,unit,dist,TAU,rng,zero,rot,label,world,order,csv,read,list,ci,dwell,shuffle,sum,json} from './common.mjs'
import {planes,tape} from './stream/wire.mjs'
const {abs,cos,sin,hypot}=Math
const bank=read('teachers.csv').trim().split('\n').slice(1).map(l=>l.split(',').map(Number))
const K=1200,delay=3500+384+24*360+960+360+4096
// Compute proximity tracks of isolated impulses prior to evaluating the streams.
const paths=states[0].map(s=>[-1,1].map(y=>{
 const a=P.copy(s);P.transform(a,'scale',.01*y)
 return list(12,()=>{const g=P.gate(a.h);free(a,'Z');return g})
}))
const parityGap=Math.max(...[0,1].flatMap(i=>paths[i].flatMap((v,j)=>v.map((x,k)=>abs(x-paths[i+2][j][k])))))
assert(parityGap<1e-13)
function teach(row,o){
 const [h,,,,,,tu,tv]=row
 const [a,b]=prepare(rng(779911+541*h)()*TAU,987331+13*h)
 const header=live(a,b,rules.half,{...o,threshold:1e-8})
 const train=pattern([tu,tv],startAngle(o),o.direction),arr=[]
 for(let n=0;n<360;n++){
   const enabled=train.some(z=>mod((n+.5)/360-z.rise)<z.length)
   const {h,v}=b[0];link(a[0],b[0],enabled,'spring');free(a[1],'Z');free(b[1],'Z')
   arr.push(abs(springSignal(h,v,b[0].v,b[0].z))>1e-8)
 }
 const result=decode(header,arr)
 assert.equal(result.reason,'ok')
 assert.equal(result.o.start,o.start);assert.equal(result.o.direction,o.direction)
 const phase=Math.atan2(result.w[1],result.w[0]),gap=Math.acos(Math.min(1,hypot(...result.w)/.75))
 const stores=[-1,1].map(y=>{const c=P.copy(b[0]);P.transform(c,'turn',phase+y*gap);return c})
 return {state:[b[0],...stores],log:{header:header.join(' '),ticks:result.ticks.join(' '),sector:result.o.start,sense:result.o.direction}}
}
function recall([b,c,d]){
 const y=P.angle(b)
 const e=unit(P.angle(c)-y),f=unit(P.angle(d)-y)
 return e.map((x,i)=>.375*(x+f[i]))
}
function retain(state){
 for(let n=0;n<4096;n++)for(const cell of state)free(cell,'Z')
 return state
}
// The spring sees the old sender position. Its approximately four-cycle free trace
// has only two distinguishable proximity classes. Use no impulse sign to find the class.
function listen(H,V,Z,guess,history){
 let bits=0
 for(let j=0;j<12;j++){
   const v=V[j+1]-.8*V[j]-.05*Z[j+1]+.3*(H[j]-target)
   if(abs(v+.1*(H[j]-target))<abs(v))bits|=1<<j
 }
 if(!bits)return {answer:guess,bits}
 let guess0=guess,guess1=guess
 for(let c=0;c<2;c++){
   let low=0,high=0,x=H[0],y=x,v=V[0],u=v
   const [lo,hi]=paths[c]
   for(let j=0;j<12;j++){
    const f=(bits>>j)&1
    v=.8*v+.05*Z[j+1]-(.30+.10*f*lo[j])*(x-target)
    u=.8*u+.05*Z[j+1]-(.30+.10*f*hi[j])*(y-target)
    x+=v;y+=u
    low+=(H[j+1]-x)**2+(V[j+1]-v)**2
    high+=(H[j+1]-y)**2+(V[j+1]-u)**2
   }
   history[c]+=Math.min(low,high)
   const a=low===high?guess:low<high?-1:1
   if(c===0)guess0=a;else guess1=a
 }
 return {answer:history[0]<=history[1]?guess0:guess1,bits}
}
function run(frozen,input,policy){
 const cells=frozen.map(P.copy),[b,s,t]=cells
 const source=P.copy(states[0][input.ac])
 const base=recall(cells),history=[0,0],errors=[0,0,0]
 const H=new Float64Array(13),V=new Float64Array(13),Z=new Float64Array(13)
 let right=0,first=0,late=0,gates=0,drops=0,drift=0,skip=false,disabled=0,firstOff=-1
 let mask,requestScore=0,tick=0
 for(let i=0;i<K;i++){
   // Freeze choices for a complete 30-packet revolution. Only requests already served enter the optional guard.
   if(i%30===0){
     const w=recall(cells)
     drift=Math.max(drift,dist(w,base))
     if(policy==='watch'&&i&&i%60===0){
        skip=requestScore<0;requestScore=0
        if(skip&&firstOff<0)firstOff=i
     }
     const direction=dwell(w)
     mask=planes(policy==='uniform'||skip?zero:policy==='longest'?label(best(direction)):policy==='avoid'?label(best(direction.map(x=>-x))).map(x=>-x):w)
   }
   const p=input.packets[i]
   if(skip)disabled++
   P.transform(source,'scale',p.sign*.01)
   let actual=0
   for(let n=0;n<=12;n++){
     H[n]=b.h+1e-9*input.X[tick];V[n]=b.v+1e-9*input.Y[tick];Z[n]=b.z
     if(n===12)break
     const enabled=policy!=='blocked'&&mask[(tick+input.origin)%360]===p.route
     gates+=+enabled;actual|=enabled<<n
     link(source,b,enabled,'spring');free(s,'Z');free(t,'Z');tick++
   }
   const result=listen(H,V,Z,p.guess,history)
   drops+=+(actual!==result.bits)
   const ok=+(result.answer===p.sign)
   errors[p.route]+=1-ok;right+=ok
   if(i<600)first+=ok;else late+=ok
   if(policy==='watch')requestScore+=dwell(base)[p.route]-dwell(zero)[p.route]
 }
 assert(cells.every(x=>x.m===0)&&source.m===0)
 assert(drift<1e-9)
 return {right,first,late,gates,drops,disabled,firstOff,drift,cls:history[0]===history[1]?-1:+(history[1]<history[0]),e0:errors[0],e1:errors[1],e2:errors[2]}
}
const all=[],log=[]
const assignment=shuffle(list(192,i=>i%12),rng(71205821))
const controls=['copy','longest','avoid','uniform','blocked','watch']
for(const row of bank){
 const [h,fav,dir,p0,p1,p2]=row
 const {state,log:header}=teach(row,orders[assignment[h]])
 const original=recall(state),kept=retain(state),w=recall(kept)
 assert(dist(original,w)<1e-10)
 log.push({h,fav,dir,...header,u:w[0],v:w[1],x0:original[0],x1:original[1]})
 const v=tape({h:h+773,p0,p1,p2},K)
 const random=rng(990143+h*72),other=rng(1971471+h*31)
 const swap=world(fav,-dir),independent=world(fav,random()<.5?1:-1)
 const alternatives=v.packets.map(()=>other())
 const previous=JSON.stringify(kept)
 for(const kind of ['stable','switch','opposite','independent']){
   const packets=v.packets.map((p,i)=>kind==='stable'||kind==='switch'&&i<600?p:
     {...p,route:order(kind==='independent'?independent:swap,alternatives[i])})
   for(const policy of (kind==='stable'?controls:['copy','uniform','watch'])){
     const r=run(kept,{...v,packets},policy)
     all.push({h,fav,dir,kind,policy,...r,parity:v.ac%2,correctClass:+(v.ac%2===r.cls),rate:r.right/(delay+K*12)})
   }
 }
 assert.equal(JSON.stringify(kept),previous)
}
const output=[]
for(const kind of ['stable','switch','opposite','independent']){
 const rows=all.filter(r=>r.kind===kind)
 const arm=name=>rows.filter(r=>r.policy===name),copy=arm('copy')
 for(const policy of new Set(rows.map(r=>r.policy))){
   const a=arm(policy)
   const [acc,lo,hi]=ci(a.map(r=>r.right/K)),[gain,lower,upper]=ci(a.map((r,i)=>(r.right-copy[i].right)/K))
   const [lateGain,lateLow,lateHigh]=ci(a.map((r,i)=>(r.late-copy[i].late)/600))
   output.push({kind,policy,n:a.length,correct:sum(a.map(r=>r.right)),acc,lo,hi,gain,lower,upper,
    first:avg(a.map(r=>r.first/600)),late:avg(a.map(r=>r.late/600)),lateGain,lateLow,lateHigh,
    rate:avg(a.map(r=>r.rate)),gates:sum(a.map(r=>r.gates)),drops:sum(a.map(r=>r.drops)),disabled:avg(a.map(r=>r.disabled)),classMatches:sum(a.map(r=>r.correctClass)),drift:Math.max(...a.map(r=>r.drift))})
 }
}
csv('relay',all);csv('relay_summary',output);csv('relay_log',log);json('relay_meta',{K,delay,period:360,parityGap,controls})
console.table(output.map(({kind,policy,acc,late,lateGain,classMatches,disabled})=>({kind,policy,acc,late,lateGain,classMatches,disabled})))
