// Count costs and measured-error comparisons on equal-width alphabets.
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {make,startRows,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {gate,supports} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {send} from './radio.mjs'
import {springSignal,link} from '../../NGI_07_20261225/gate/spring.mjs'
import {isOpen,encode} from '../../NGI_07_20261225/gate/pulse.mjs'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {readFileSync} from 'node:fs'
const g=JSON.parse(readFileSync(new URL('../../../notebook/043_Monster_Cube/geometry.json',import.meta.url)))
const geom=frame({vertices:g.shell,faces:g.faces})
const scales=[.86,.89,.91,.93,.95,.82]
const range=[]
function check(s,a){
 const p=gate(geom,s,a).panels
 assert.equal(p.length,3)
 for(const x of p)assert.equal(!!x.count,isOpen(s,a))
 return Math.max(...supports(s,a))
}
for(const s of scales){
 let l=0,h=30
 for(let i=0;i<50;i++){
   const m=(l+h)/2
   if(isOpen(s,m))h=m;else l=m
 }
 const d=1-h/30
 range.push({s,entry:h,duty:d,nominal:25*d})
 for(const dir of [-1,1])for(const off of [0,.23,.5,.77])for(let j=0;j<150;j++){
   const a=(j+off)*60/25*dir
   for(const panel of gate(geom,s,a).panels){
     assert.equal(!!panel.count,isOpen(s,a))
     if(s===.82)assert(!panel.count)
   }
 }
}
const slew=[]
// Scale changes confined to a closed region on either side of a support cusp.
// The extra .82 delimiter may use more than three ticks to keep the same rate.
for(const period of [23.75,30.4,32]){
 let maxRate=0,peak=-Infinity,points=0
 for(const s of scales)for(const t of scales){
   const total=Math.max(3,Math.abs(t-s)/.03)
   const before=s===.82?total-1.5:1.5,after=total-before
   maxRate=Math.max(maxRate,Math.abs(t-s)/total)
   for(let j=0;j<=300;j++){
     const u=j/300,angle=60*(u*(before+after)-before)/period
     const v=check(s+u*(t-s),angle)
     assert(v<0);peak=Math.max(peak,v)
     points+=3
   }
 }
 slew.push({period,maxRate,peak,points})
}
// An intact pulse center differs by at most 0.5 tick from the analog center.
// The three-gap local slope error is <=1/3 tick at constant speed.
const minPeriod=30.4,nearest=range.slice(0,5).map(({s,duty},i)=>{
 const neighbor=Math.min(...range.slice(0,5).map((x,j)=>j===i?Infinity:Math.abs(duty-x.duty)))
 const gap=neighbor*(minPeriod-1/3)/2
 const bound=2+duty/3
 assert(bound<gap&&bound<2.35)
 return {s,gap,bound,spare:gap-bound}
})
function oldWidth(a,b,j,n,slip){
 const scale=encode(Math.PI*j/510,8,3)
 let c=0
 for(let i=0;i<n;i++){
   const {v,h}=b[0]
   link(a[0],b[0],isOpen(scale,60*(i+.23)/n),'spring')
   free(a[1],'Z');free(b[1],'Z')
   c+=+(Math.abs(springSignal(h,v,b[0].v,b[0].z))>1e-10)
 }
 const z=Math.max(0,Math.min(n,c+slip))
 return Math.max(0,Math.min(255,Math.round((z*772/n)/3)-1))
}
const budget=[]
for(const [code,n] of [['old',772],['six',772],['six',4632],['old',150],['six',150],['old',25]]){
 const [a,b]=startRows(207414,2).map(r=>{
   const v=make('fixed',r,.47);advance(v,4096);return v.pair
 })
 let clean=0,corrupted=0,worstErr=0
 const errorModel=code==='six'?'alternating one tick plus one lost count':'one count slip'
 for(let j=0;j<256;j++){
   for(const slip of [0,-1,1]){
     let result
     if(code==='old')result=oldWidth(a,b,j,n,slip)
     else{
       const r=send(a,b,j,{window:n/6,fullTurn:true,adjust:slip?[1,-1,1,-1,1,-1].map(x=>slip*x):undefined,erase:slip?j%6:undefined})
       result=r.word;assert.equal(r.ticks,n)
     }
     if(slip)corrupted+=+(j===result)
     else clean+=+(j===result)
     if(result!==null)worstErr=Math.max(worstErr,Math.abs(j-result))
   }
 }
 const degrees=code==='old'?60:360
 budget.push({code,n,degrees,speed:degrees/n,relativeSpeed:degrees/n*772/60,clean,corrupted,worstErr,errorModel})
}
console.log({budget,slew,nearest})
writeFileSync('cost.json',JSON.stringify({range,nearest,budget,slew},null,2)+'\n')
