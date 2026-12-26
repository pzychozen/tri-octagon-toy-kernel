// Model-assisted control. Only the local lower clock's CURRENT oscillator,
// registered display, bearing and change reading at a contact. No payload.
import {read,simulate} from '../NGI_18_Encounter/observer.mjs'
import {ears,near,save,total,upper} from './lower.mjs'
import assert from 'node:assert/strict'
const k=[1,1.2208964704604097,6.35310346037241],g=.6625,eps=.003,a=1-3*g
const phase=t=>(t%12)*Math.PI/6,macro=t=>.618*Math.cos(3*(phase(t)-.244))*Math.exp(-.577*.02*t)
const norm=w=>Math.hypot(...w)
function areas(w){
 const z=(i,j)=>.5*(w[i]*w[j+1]-w[i+1]*w[j])
 return [z(2,4),z(4,0),z(0,2)]
}
// The horizontal bearing and the current normalized signed areas give
// a scalar equation if the macro and chiral rays are sufficiently distinct.
function magnitude(w,angle,t){
 const [x,y]=areas(w),theta=phase(t),r=angle*Math.PI/180
 const top=macro(t)*Math.sin(theta-r),bottom=x*Math.sin(r)-y*Math.cos(r)
 if(Math.abs(bottom)<1e-9||Math.abs(top)<1e-9)return null
 const u=top/bottom
 if(!(u>0))return null
 return 2*u/(1+Math.sqrt(1+4*u))
}
function reconstruct(w,angle,t,mode,measured){
 const r=mode==='full'?measured:mode==='unit'?1:magnitude(w,angle,t)
 if(!r||r>4)return null
 let y=w.map(x=>x*r)
 const b=Array(6),x=Array(6)
 for(let step=0;step<15;step++){
    for(let i=0;i<6;i++)x[i]=y[i]
    let err
    for(let it=0;it<24;it++){
       for(let i=0;i<6;i+=2){
          const alpha=eps*(k[i/2]-x[i]*x[i]-x[i+1]*x[i+1])
          b[i]=y[i]-x[i]*alpha;b[i+1]=y[i+1]-x[i+1]*alpha
       }
       const sumR=g*(b[0]+b[2]+b[4]),sumI=g*(b[1]+b[3]+b[5])
       err=0
       for(let i=0;i<6;i++){
          const z=(b[i]-(i%2?sumI:sumR))/a
          err=Math.max(err,Math.abs(x[i]-z));x[i]=z
       }
       if(err<2e-14)break
    }
    if(!(err<1e-12)||norm(x)>4)return null
    for(let i=0;i<6;i++)y[i]=x[i]
 }
 const p=t-15,q=norm(y),m=macro(p)*q/(1+q),v=areas(y)
 const X=v[0]+m*Math.cos(phase(p)),Y=v[1]+m*Math.sin(phase(p))
 if(v[2]+m<=1e-9||Math.hypot(X,Y)<=1e-9)return null
 const degree=(Math.atan2(Y,X)*180/Math.PI+360)%360
 if(Math.abs((degree+90)%120)<1e-6||Math.abs((degree+90)%120-120)<1e-6)return null
 return near(degree)
}
const modes=['angle','rounded','full','unit']
const results=[],linked=[]
for(const start of [15100,25100,35100])for(let seed=start;seed<start+128;seed++){
 const {series,omega}=read(process.argv[2],seed),{frames}=simulate(series,{origin:30})
 const local=ears(frames)
 const rows=modes.map(mode=>({seed,mode,seen:0,exits:0,wrong:0,wait:0,flips:0,holds:0,badEvent:0}))
 const last=modes.map(()=>null),hints={angle:[],full:[]}
 for(const [t,x] of local.entries())if(x){
    const w=omega[t] // corrected for orientation, equivalent to undoing the conjugate convention
    for(const [i,mode] of modes.entries()){
       const b=mode==='rounded'?Math.round(frames[t].Z.angle*100)/100:frames[t].Z.angle
       const measured=mode==='full'?Math.hypot(...[0,1,2].map(j=>series['mag'+j][t])):null
       let j=reconstruct(w,b,t,mode,measured)
       if(j===x.d)j=null  // impossible for a nonzero turn
       if(hints[mode])hints[mode][t]=j
       const post=j===null?null:(j-x.d+3)%3
       const change=post!==null&&last[i]?.t===t-2&&last[i].post!==null?post!==last[i].post:null
       last[i]={t,post}
       const r=rows[i];r.seen++
       if(j===null)r.wait++
       else if(j===frames[t].due.j)r.exits++
       else r.wrong++
       if(change!==null){
           if(change!==frames[t-15].flip)r.badEvent++
           else if(change)r.flips++;else r.holds++
       }
    }
 }
 for(const mode of ['angle','full']){
   const seen=local.map((a,t)=>a&&({...a,exit:hints[mode][t]}))
   for(const delay of [0,14]){
     const found=upper(seen,false,delay)
     assert.equal(found.size,seen.filter(Boolean).length)
     const z={seed,mode,wait:String(delay),seen:found.size,exits:0,wrong:0,flips:0,holds:0,badEvent:0}
     for(const [t,r] of found){
        if(r.pins.size===1){if(r.pins.has(frames[t].due.j))z.exits++;else z.wrong++}
        if(r.flips.size===1){
           if(!r.flips.has(+frames[t-15].flip))z.badEvent++
           else if(r.flips.has(1))z.flips++;else z.holds++
        }
     }
     assert.equal(z.wrong+z.badEvent,0)
     linked.push(z)
   }
 }
 results.push(...rows)
}
const summary=[]
for(const cohort of ['original','fresh'])for(const mode of modes){
 const stats=total(results.filter(r=>r.mode===mode&&(r.seed>=35100)===(cohort==='fresh')))
 summary.push({cohort,mode,...stats})
}
const combinations=[]
for(const cohort of ['original','fresh'])for(const mode of ['angle','full'])for(const wait of ['0','14']){
  const v=total(linked.filter(r=>r.mode===mode&&r.wait===wait&&(r.seed>=35100)===(cohort==='fresh')))
  combinations.push({cohort,mode,wait,...v})
}
console.table(combinations);save('linked',linked);save('model',combinations)
save('rewind',results);save('local',summary)
