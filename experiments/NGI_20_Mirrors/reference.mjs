// An exact conjugate companion for the real zero-drive zero-kick recurrence.
// No second state is silently inferred from a payload in the rotated frame.
// Every paired arm explicitly transmits the same rotation on both members.
import {loadPair,calendar,replay} from '../NGI_19_Attention/route.mjs'
import {read} from '../NGI_18_Encounter/observer.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const dir=process.argv[2],rows=[],sums={}
function spin(v,a){
 const c=Math.cos(a),s=Math.sin(a)
 return v.map((x,i)=>x*c+(i%2?v[i-1]:-v[i+1])*s)
}
const mirror=v=>v.map((x,i)=>i%2?-x:x)
function dot(x,y){
 let r=0,i=0
 for(let j=0;j<x.length;j+=2){r+=x[j]*y[j]+x[j+1]*y[j+1];i+=x[j]*y[j+1]-x[j+1]*y[j]}
 return [r,i]
}
const abs2=z=>z[0]**2+z[1]**2
const same=(u,v)=>u[0]*v[0]+u[1]*v[1]
function axis(x){
 const a=[x[0]+x[2]+x[4],x[1]+x[3]+x[5]]
 return Math.hypot(...a)<1e-9?null:Math.atan2(a[1],a[0])
}
function half(v){return v.map((x,i)=>2*(v[i%2]+v[2+i%2]+v[4+i%2])/3-x)}
const one=v=>({x:v,y:mirror(v)})
function compare(now,a,b){
 const z=dot(now.x,a),w=dot(now.y,b),hz=dot(now.x,half(a)),hw=dot(now.y,half(b))
 const shape=abs2(z)>=.99,parity=abs2(hz)>=.995,base=shape&&parity
 // Reconstruct squared real overlap up to a sign from a shared rotation.
 const real2=(u,v)=>(Math.sqrt(abs2(u)*abs2(v))+same(u,v))/2
 const d=[axis(now.x),axis(now.y),axis(a),axis(b)],good=d.every(x=>x!==null)
 const agrees=good && Math.cos(d[0]-d[1]-d[2]+d[3])>=.99
 return [+shape,+(base&&z[0]>=Math.sqrt(.30)),+good,+agrees,+(base&&agrees),
    +(base&&real2(z,w)>=.30),+(base&&real2(hz,hw)>=.995),+(base&&real2(hz,hw)>=.995&&agrees)]
}
const cols='shape original defined D shapeParityD pairedBearing pairedHalf pairedHalfD'
for(const start of [14100,15100])for(let seed=start;seed<start+128;seed++){
 const pair=loadPair(dir,seed),C=calendar(pair,15,30),alt=read(dir,start+(seed-start+47)%128)
 let turn=-1
 const shots=new Set()
 const run=replay(C,'align',-1,true,v=>{
   const k=Math.floor(v.t/12)
   if(k===turn||!v.heard||v.miss<8||v.gapAge<8||v.same||!v.high||Math.floor(v.t%12/2)!==k%6)return false
   turn=k;shots.add(v.t);return true
 })
 const log={}
 const treatments=['own','own90','vary','oneFace90','other','other90','offset47','inverse']
 function add(scope,key,v){
    const n=scope+','+key,tot=start+','+n
    for(const a of [log[n]??=Array(9).fill(0),sums[tot]??=Array(9).fill(0)]){
       a[0]++;v.forEach((x,i)=>a[i+1]+=x)
    }
 }
 for(const t of run.hits){
   const i=t-15,x=one(pair.own.omega[t]),m=one(pair.own.omega[i]),f=one(pair.other.omega[i]),j=one(alt.omega[i])
   const rot=(p,a,b=a)=>compare(x,spin(p.x,a),spin(p.y,b))
   const ninety=Math.PI/2
   const values=[rot(m,0),rot(m,ninety),rot(m,(seed*7+13*t)%359*Math.PI/180),rot(m,ninety,0),rot(f,0),rot(f,ninety),rot(j,0),rot(m,Math.PI)]
   for(const k of [1,2,7])assert(values[0].every((v,j)=>j===1||v===values[k][j]))
   assert(values[4].every((v,j)=>j===1||v===values[5][j]))
   for(let k=0;k<values.length;k++){
      add('all',treatments[k],values[k])
      if(shots.has(i))add('redirect',treatments[k],values[k])
   }
 }
 for(const scope of ['all','redirect'])for(const key of treatments){
   const k=scope+','+key
   rows.push([seed,k,...(log[k]??Array(9).fill(0))].join(','))
 }
}
const header='seed,scope,payload,n,'+cols.replaceAll(' ',',')
assert.equal(sums['14100,all,own'][0],76059)
assert.equal(sums['14100,all,other'][2],2846)
const file=new URL('reference.csv',import.meta.url),body=[header,...rows].join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file,body)
else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),body)
console.log('n '+cols)
for(const [key,row] of Object.entries(sums))if(key.includes('all,')||key.includes('15100,redirect'))console.log(key,row.join(' '))
