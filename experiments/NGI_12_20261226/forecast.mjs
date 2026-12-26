import {G,read,rng,shuffle,csv,mean,json} from './common.mjs'
import assert from 'node:assert/strict'
const {V,delta,group,sites,d2,keys,nearest,unpack,rad,mod}=G
const ranges=read('windows.csv').trim().split('\n').slice(1).map(line=>line.split(',').map(Number))
const hit=(k,t)=>ranges[k][7]&&Math.abs(mod(t-ranges[k][10]+180)-180)<=ranges[k][11]/2+1e-9
// Tables are fitted over uniformly spaced examples. No row from the test set enters the fit.
const shift=10,bin=t=>Math.floor(mod(t)/10),r=rng(900251)
const shuffleA=shuffle(group,r),shuffleB=shuffle(group,r)
const sameHeight=keys.map(k=>+(V[unpack(k)[0]][2]===V[unpack(k)[1]][2]))
const mixed=keys.map(k=>mod(shuffleA[unpack(k)[0]]-shuffleB[unpack(k)[1]],3))
const schemes={
 base:()=>0, different:k=>+(delta[k]>0), angle:(k,t)=>bin(t),
 binaryAngle:(k,t)=>2*bin(t)+(delta[k]>0),signedAngle:(k,t)=>3*bin(t)+delta[k],
 mixedAngle:(k,t)=>3*bin(t)+mixed[k],height:k=>sameHeight[k],
 heightAngle:(k,t)=>2*bin(t)+sameHeight[k],
 heightOffset:(k,t)=>6*bin(t)+3*sameHeight[k]+delta[k]
}
const make=(n,d,c,offset)=>Array.from({length:n},(_,i)=>{
 const now=d*(i+offset)*360/n,t=mod(now+shift*d),z=nearest(t,c).top
 const y=new Uint8Array(324);for(const k of z)y[k]=1
 return {now,t,y}
})
const train=make(720,1,.84,.37),test=[...make(720,-1,.99,.83),...make(720,1,.78,.19)]
const scores=[]
for(const [name,f] of Object.entries(schemes)){
 const num=new Float64Array(216),den=num.slice()
 for(const {t,y} of train)for(const k of keys){const i=f(k,t);num[i]+=y[k];den[i]++}
 let s=0,hits=0,n=0
 for(const {t,y} of test)for(const k of keys){
   const i=f(k,t);assert(den[i]>0)
   const p=num[i]/den[i];s+=(p-y[k])**2;n++;hits+=y[k]
 }
 scores.push({name,cells:den.filter(v=>v>0).length,n,hits,brier:s/n,skill:1-s/n/(scores[0]?.brier??(s/n))})
}
assert(Math.abs(scores[0].brier-scores[1].brier)<1e-11)
csv('forecast',scores);console.table(scores)
// With registration known, ordered squared distances to the seam triangle recover relative angle.
const results=[]
for(const noise of [0,.0001,.001,.01,'reverse','swap']){
 let exact=0,transitions=0,success=0,miss=0,extra=0,tAbs=0,peak=0,positives=0
 const u=rng(7817251)
 for(const {now,t,y} of test){
   const dir=now<0?-1:1,c=dir<0?.99:.78
   const p=sites(now,c,.93+.06*Math.sin(now*rad*2))
   const [a,b,d]=(noise==='swap'?[0,10,3]:[0,3,10]).map(i=>{
     const err=(2*u()-1)*(typeof noise==='number'?noise:0)
     return (Math.sqrt(d2(p[i],p[18]))+err)**2
   })
   const theta=Math.atan2(Math.sqrt(3)*(d-b),b+d-2*a)/rad
   const forecast=mod(theta+(noise==='reverse'?-dir:dir)*shift)
   const error=Math.abs(mod(forecast-t+180)-180)
   tAbs+=error;peak=Math.max(error,peak)
   const earlier=nearest(now,c).top
   let fails=0
   for(const k of keys){
     const f=+hit(k,forecast),current=+earlier.includes(k)
     positives+=y[k];miss+=y[k]&&!f?1:0;extra+=!y[k]&&f?1:0;fails+=+(f!==y[k])
     if(y[k]!==current){transitions++;success+=+(f===y[k])}
   }
   exact+=+!fails
   if(noise===0)assert(error<1e-10)
 }
 results.push({noise,poses:test.length,exact,positives,miss,extra,transitions,success,meanError:tAbs/test.length,peak})
}
assert.equal(results[0].exact,test.length)
csv('probes',results);console.table(results)
const pairs=[0,3,10].map(i=>[0,1].map(n=>{
 const t=n? -110:110,p=sites(t)
 return {outer:i,theta:t,length:Math.sqrt(d2(p[i],p[18])),target:hit(54,t+shift)}
}))
assert.equal(pairs[0][0].length,pairs[0][1].length)
assert.notEqual(pairs[0][0].target,pairs[0][1].target)
json('ambiguity',pairs)
