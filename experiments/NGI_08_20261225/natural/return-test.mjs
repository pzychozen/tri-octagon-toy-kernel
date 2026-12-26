// Independent channel calibration. No participant has the expected message.
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {echo} from './echo.mjs'
import {make,advance,observe,input,startRows,rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const seed=804347,r=rngFor(seed),rows=startRows(seed+1,1024)
const create=i=>{const s=make('fixed',rows[i],r()*2*Math.PI);advance(s,4096);return s}
const tests={clean:{},fine:{levels:255},blocked:{blockForward:true},blockedEcho:{blockReverse:true},blockedGrant:{blockGrant:true},
 forward:{forwardSlip:1},return:{returnSlip:-1},paired:{forwardSlip:1,returnSlip:-1},
 reversed:{forwardSpin:-1},bothReversed:{forwardSpin:-1,returnSpin:-1}}
const groups=Object.fromEntries(Object.keys(tests).map(name=>[name,{n:0,correct:0,reject:0,harm:0,maxError:0,firstFault:null}]))
for(let i=0;i<512;i++){
 const a=create(i*2),b=create(i*2+1)
 const w=(r()>.5?-1:1)*(15+150*r())*Math.PI/180
 const {r:x,i:y}=observe(a,input[0])
 P.transform(a.pair[0],'turn',w-Math.atan2(y,x))
 const common=2*Math.PI*r()
 a.pair.forEach(t=>P.transform(t,'turn',common))
 for(const [name,config] of Object.entries(tests)){
   const s=groups[name],p=echo(a,b,config)
   s.n++
   assert.equal(p.ticks,6*(config.levels??25))
   if(!p.grant){s.reject++;continue}
   const err=Math.abs(Math.abs(w)/2-p.k)
   s.maxError=Math.max(s.maxError,err*180/Math.PI)
   if(err>p.error+1e-10||p.sign!==Math.sign(w)){s.harm++;s.firstFault??={w,p}}else s.correct++
 }
}
for(const [k,s] of Object.entries(groups)){
 const expected=['clean','fine'].includes(k)?'correct':['paired','bothReversed'].includes(k)?'harm':'reject'
 assert.equal(s[expected],s.n,k)
}
console.table(Object.entries(groups).map(([name,{n,correct,reject,harm,maxError}])=>({name,n,correct,reject,harm,maxError})))
writeFileSync('return.json',JSON.stringify({seed,groups},null,2)+'\n')
