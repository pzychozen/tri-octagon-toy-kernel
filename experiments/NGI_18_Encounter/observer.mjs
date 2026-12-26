// Read-only Lab recordings. The policy sees side, present pole, and the decision
// on the eligible incoming packet. Only the grader has access to payload labels.
import {readFileSync} from 'node:fs'
const lab=new URL('../../notebook/TriOcta_Lab/',import.meta.url)
const web=f=>import(new URL('web/'+f+'.js',lab))
export const {readZ,defaults,simulate,az,dist}=await web('return-flow')
const {gatePair}=await web('return-gates')
const {signature,compareReturns}=await web('return-identity')
export function read(folder,seed){
 const src=readFileSync(folder+'/'+seed+'.bin')
 const v=new Float64Array(src.buffer,src.byteOffset,src.byteLength/8)
 const t=Array.from({length:5000},(_,i)=>i)
 if(v.length!==9*t.length)throw Error('incomplete trajectory')
 const series={t}
 for(const [k,field] of ['mag','arg','Z_vec'].entries())for(let j=0;j<3;j++)
   series[field+j]=t.map(i=>v[9*i+3*k+j])
 return {series,omega:t.map(i=>signature(series,i))}
}
function bits(seed,t,key){
 let x=Math.imul(seed+1,0x9e3779b1)^Math.imul(t+1,0x85ebca6b)^Math.imul(key,0xc2b2ae35)
 x=Math.imul(x^(x>>>16),0x7feb352d);x=Math.imul(x^(x>>>15),0x846ca68b)
 return ((x^(x>>>16))>>>0)/4294967296
}
// The router is evaluated only at the current sample. Neither sign choice can
// affect whether the exchange mode launches. All incoming scores are computed
// at arrival from an immutable transit buffer. No foreknowledge in the policy.
export function tape(A,B,seed,{origin,delay,reader,mixed}){
 const p={...defaults,origin,delay,reader}
 const mask=Array.from({length:p.period},(_,i)=>gatePair((origin+i*360/p.period)%360,p.scale,p.offset,p.reverse,p.shared).mask)
 const frames=A.series.t.map(t=>{
   const Z=readZ(A.series,t,p),side=Z.side>0?1:0
   const active=Z.valid&&!!(mask[t%p.period]&(1<<side))&&dist(Z.angle,az(Z.j))<=p.width+1e-9
   return {side,active,j:Z.j,angle:Z.angle,foreign:mixed&&bits(seed,t,1)<.5,
     explore:bits(seed,t,2),coin:bits(seed,t,3)<.5?0:1,sham:bits(seed,t,4)<.5?0:1}
 })
 for(let t=delay;t<frames.length;t++){
   const a=frames[t-delay],b=frames[t]
   if(!a.active||!b.active||a.side===b.side)continue
   // Precompute a comparison once per possible arrival. Its value is revealed
   // to the learner only after an actual route reaches the current active gap.
   const v=compareReturns(A.omega[t],(a.foreign?B:A).omega[t-delay],reader,delay)
   b.match=+v.accepted
   b.valid=v.valid
   b.mask=0
   for(let d=0;d<2;d++){
     const j=(a.j+2-d)%3
     if(dist(b.angle,az(j))<=p.width+1e-9)b.mask|=1<<d
   }
 }
 return {frames,p}
}
export const rules=['hold','always','ifYes','ifNo','positive','coin','touch','blind','sham','learn','learnFrozen','earlyFreeze','touchWithBit']
const targets=new Set(['touch','blind','sham','learn','learnFrozen','earlyFreeze','touchWithBit'])
// One cell holds two sign-specific observation counts and two success counts.
// The sign code is 0 = -120°, 1 = +120°. No historical payload enters a cell.
export function run(T,rule,log=null){
 const {frames,p}=T, delay=p.delay
 const poles=[0,0],N=new Uint32Array(8),W=new Uint32Array(8)
 const learned=targets.has(rule),useVerdict=['learn','learnFrozen','earlyFreeze','touchWithBit'].includes(rule)
 const credit=new Int8Array(delay).fill(-1),sign=new Uint8Array(delay)
 const totals=()=>({sent:0,own:0,foreign:0,heard:0,ownYes:0,falseYes:0,meeting:0,flips:0,
   onYes:0,onNo:0,flipYes:0,flipNo:0,training:0})
 const all=totals(),late=totals(),after256=totals()
 for(let t=0;t<frames.length;t++){
   const cur=frames[t],i=t%delay,live=t>=delay&&frames[t-delay].active
   const lateTick=t>=2500,training=rule==='earlyFreeze'?t<256:rule!=='learnFrozen'||!lateTick
   const a=live?frames[t-delay]:null,dir=sign[i]
   const hit=live&&!!(cur.mask&(1<<dir)),yes=hit&&cur.match===1
   const meet=hit&&cur.j===(a.j+2-dir)%3
   // The old flight's reward comes first, using its own stored assignment.
   if(live&&credit[i]>=0&&training){
     const k=credit[i]
     N[k]++;W[k]+=(rule==='touch'||rule==='touchWithBit')?+hit:+yes
     all.training++;if(t-delay>=2500)late.training++;if(t-delay>=256)after256.training++
   }
   credit[i]=-1
   if(live){
     for(const out of [all,...(t-delay>=2500?[late]:[]),...(t-delay>=256?[after256]:[])]){
       out.sent++
       if(a.foreign)out.foreign++;else out.own++
       out.heard+=+hit
       if(yes)out[a.foreign?'falseYes':'ownYes']++
     }
   }
   if(!cur.active)continue
   const side=cur.side,before=poles[side]
   let choice=before
   if(meet){
     if(learned){
       const bit=useVerdict?+yes:rule==='sham'?cur.sham:0
       const k=4*side+2*bit
       const lo=(1+W[k])/(2+N[k]),hi=(1+W[k+1])/(2+N[k+1])
       choice=training&&cur.explore<.10?cur.coin:hi===lo?before:+(hi>lo)
       if(training)credit[i]=k+choice
     }else if(typeof rule==='number')choice=(rule>>(2*side+(+yes)))&1
     else if(rule==='coin')choice=cur.coin
     else if(rule==='positive')choice=1
     else if(rule==='always'||(rule==='ifYes'&&yes)||(rule==='ifNo'&&!yes))choice=1-before
     else if(!['hold','ifYes','ifNo'].includes(rule))throw Error(rule)
     for(const out of [all,...(lateTick?[late]:[]),...(t>=256?[after256]:[])]){
       out.meeting++;out[yes?'onYes':'onNo']++
       if(choice!==before){out.flips++;out[yes?'flipYes':'flipNo']++}
     }
   }
   poles[side]=choice
   sign[i]=choice
   if(log)log.push([t,side,cur.j,hit?+yes:-1,+meet,choice,+(choice!==before),all.ownYes+all.falseYes,all.heard])
 }
 return {all,late,after256,N:[...N],W:[...W]}
}
