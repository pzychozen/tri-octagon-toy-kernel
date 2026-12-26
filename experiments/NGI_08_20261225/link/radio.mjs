// NGI 08. Isolated 042 spring radio. All four faces advance in place.
// The controller receives receiver telemetry only. No timing truth, states,
// sender fields, injected faults, or gate schedule reach the decoder.
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {isOpen} from '../../NGI_07_20261225/gate/pulse.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
const S=[.86,.89,.91,.93,.95],L=[4,8,12,16,21]
const {min,max,abs,floor,round}=Math
const mod=n=>(n%5+5)%5
const duty=S.map(s=>{
 let a=0,b=30
 for(let i=0;i<48;i++){const m=(a+b)/2;if(isOpen(s,m))b=m;else a=m}
 return 1-b/30
})
export function encode(j){
 if(!Number.isInteger(j)||j<0||j>=625)throw Error('payload 0..624')
 const d=[j%5,floor(j/5)%5,floor(j/25)%5,floor(j/125)]
 return [...d,mod(-d.reduce((a,v)=>a+v,0)),mod(-d.reduce((a,v,i)=>a+(i+1)*v,0))]
}
function solve(d){
 const missing=d.indexOf(-1)
 if(missing>=0){
   if(d.lastIndexOf(-1)!==missing)return null
   d[missing]=0
 }
 const x=mod(d[0]+d[1]+d[2]+d[3]+d[4]),y=mod(d[0]+2*d[1]+3*d[2]+4*d[3]+d[5])
 let corrected=missing
 if(x||y){
   const at=x===0?5:y===0?4:[0,1,2,3].find(n=>mod(x*(n+1))===y)
   if(at===undefined||missing>=0&&missing!==at)return null
   d[at]=mod(d[at]-(x||y));corrected=at
 }
 return {word:d[0]+5*d[1]+25*d[2]+125*d[3],corrected:corrected>=0,index:corrected}
}
function raw(counts){return solve(counts.map(c=>L.findIndex(l=>l-1<=c&&c<=l+2)))}
export const decode=counts=>raw(counts)?.word??null
// Constant configuration cache for the five possible contact masks at
// a given sampler setting. No values from either pair enter the cache.
const grids=new Map()
function schedule(ds,opt,w,ticks,marker){
 const {offset=.23,period=0,drift=0,shift=0,direction=1,phase=0}=opt
 if(phase<0||phase>=1||period<=-.5||period+drift<=-.5||offset<0||offset>=1)throw RangeError('timing')
 const id=[ticks,w,offset,period,drift,direction,phase].join()
 let rows=grids.get(id)
 if(!rows){
   rows=[];let t=-phase*w*(1+period),k=0
   const length=i=>w*(1+period+drift*min(1,i/(marker?13:5)))
   for(let n=0;n<ticks;n++){
     const a=n+offset
     while(a-t>=length(k)){t+=length(k);k++}
     const theta=direction*60*(a-t)/length(k)
     rows.push([k,S.map(s=>isOpen(s,theta))])
   }
   if(grids.size>=40)grids.clear()
   grids.set(id,rows)
 }
 const mask=new Uint8Array(ticks)
 for(let n=0;n<ticks;n++){
   const [k,levels]=rows[n]
   if(!marker&&k>=ds.length)continue
   const slot=(k+shift)%(ds.length+Number(marker))
   // The silent slot uses a contact-free scale .82 (verified in budget.mjs).
   if(slot<ds.length&&slot!==opt.drop)mask[n]=+levels[ds[slot]]
 }
 return mask
}
function measure(from,to,mask,opt){
 const [a,a2]=from,[b,b2]=to
 const noise=opt.noise??0,threshold=opt.threshold??1e-10
 const observed=new Uint8Array(mask.length)
 let state=opt.seed??38521
 for(let t=0;t<mask.length;t++){
   const {h,v}=b
   link(a,b,!opt.blocked&&!!mask[t],'spring')
   free(a2,'Z');free(b2,'Z')
   const e=springSignal(h,v,b.v,b.z)
   state=(Math.imul(1664525,state)+1013904223)>>>0
   observed[t]=+(abs(e+noise*(state/2147483648-1))>threshold)
 }
 return observed
}
function pulses(obs){
 let begin=-1
 const out=[]
 for(let i=0;i<=obs.length;i++){
   if(obs[i]&&begin<0)begin=i
   if(!obs[i]&&begin>=0){
     out.push({center:(begin+i)/2,count:i-begin});begin=-1
   }
 }
 return out
}
function telemetry(runs,w){
 const centers=runs.map(r=>r.center)
 const n=centers.length
 const period=n>1?(centers.at(-1)-centers[0])/(n-1):null
 const centerDrift=n===6?max(...centers.map((v,i)=>abs(v-w*(i+.5)))):null
 const deviation=n>1?max(...centers.map((v,i)=>abs(v-centers[0]-period*i))):null
 return {centers,period,centerDrift,deviation}
}
function select(runs,w,marker){
 if(!marker)return runs.length===6?runs:null
 // The one-window silence preceding digit zero creates a double gap.
 for(let i=1;i+5<runs.length;i++){
   const g=runs[i].center-runs[i-1].center
   if(1.6*w<g&&g<2.4*w)return runs.slice(i,i+6)
 }
 return null
}
function track(counts,centers,w){
 const intervals=centers.slice(1).map((t,i)=>t-centers[i])
 if(intervals.some(v=>v<.82*w||v>1.18*w))return null
 // Estimate speed from local pulse centers. Weight a wider baseline to
 // smooth the one-sample timestamp floor. No programmed error is used.
 const t=(centers[5]-centers[0])/5
 return solve(counts.map((count,i)=>{
   if(count<2)return -1
   const k=min(2,max(0,i-1)),p=(centers[k+3]-centers[k])/3
   const dur=abs(p-t)<.38?t:p
   const errors=duty.map(d=>abs(d*dur-count)),z=min(...errors)
   return z>2.35?-1:errors.indexOf(z)
 }))
}
function disturb(counts,opt){
 return counts.map((c,i)=>{
   let n=c+(opt.bad?(i%2?-1:1):0)+(opt.adjust?.[i]??0)
   if(opt.erase===i)n=0
   return max(0,min(opt.sync||opt.align?10000:opt.window??25,opt.replace?.[i]??n))
 })
}
function receive(runs,counts,ticks,w,mode,reason){
 const msg=telemetry(runs,w)
 const z=reason?null:mode==='ack'?
  counts[0]>=3&&counts[0]<=6?{word:0,corrected:false}:
  counts[0]>=19&&counts[0]<=24?{word:1,corrected:false}:null:
  mode==='raw'?raw(counts):track(counts,msg.centers,w)
 return {word:z?.word??null,ticks,counts,corrected:z?.corrected??false,
   quality:!z?'reject':z.corrected?'corrected':'clean',reason:reason??(z?null:'invalid'),telemetry:msg}
}
export function send(from,to,word,opt={}){
 const w=opt.window??25,sync=!!opt.sync,align=sync||!!opt.align||w!==25
 const ticks=sync?15*w:opt.fullTurn?Math.round(6*w):align?Math.ceil(6.36*w):6*w
 const mask=schedule(encode(word),opt,w,ticks,sync)
 const obs=measure(from,to,mask,opt),runs=pulses(obs)
 if(align){
   const seg=select(runs,w,sync)
   if(!seg)return receive(runs,[],ticks,w,'align','boundary')
   const c=disturb(seg.map(x=>x.count),opt)
   return receive(seg,c,ticks,w,'align')
 }
 const c=Array(6).fill(0)
 for(let i=0;i<ticks;i++)c[floor(i/w)]+=obs[i]
 return receive(runs,disturb(c,opt),ticks,w,'raw')
}
export function ack(from,to,yes,opt={}){
 const mask=schedule([yes?4:0],opt,25,25,false)
 const obs=measure(from,to,mask,opt)
 return receive(pulses(obs),disturb([obs.reduce((v,k)=>v+k,0)],opt),25,25,'ack')
}
