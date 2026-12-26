import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {literal,mark,fraction,markedReader,markedLive} from './marked.mjs'
import {model,fixedScale,select,contact} from './local.mjs'
import {make,startRows,rotate,rngFor,advance,input,observe} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {abs,PI,max,sign,sin,cos}=Math
const seed=781122,rnd=rngFor(seed),rows=startRows(seed+1,1024)
const result={seed,fraction,literal:0,tests:{}}
const record=(name,q,w,d)=>{
 const s=result.tests[name]??={trials:0,correct:0,erased:0,bad:0,directionFail:0,signFail:0,widthFail:0,
  maxSamples:0,maxHalfError:0,maxAngleBound:0,firstErasure:null,firstWrong:null}
 s.trials++;s.maxSamples=max(s.maxSamples,q.samples)
 if(q.k===null){s.erased++;s.firstErasure??={w,d,q};return}
 const e=abs(abs(w)/2-q.k)
 s.maxHalfError=max(s.maxHalfError,e*180/PI)
 s.maxAngleBound=max(s.maxAngleBound,q.error*180/PI)
 s.directionFail+=+(q.direction!==d);s.signFail+=+(q.sign!==sign(w));s.widthFail+=+(e>q.error+1e-10)
 if(q.direction!==d||q.sign!==sign(w)||e>q.error+1e-10){s.bad++;s.firstWrong??={w,d,q}}
 else s.correct++
}
for(let i=0;i<36000;i++){assert.equal(mark(i/100),literal(i/100));result.literal++}
const prepared=r=>{const q=make('fixed',r,PI*rnd());advance(q,4096);return q}
for(let i=0;i<512;i++){
 const a=prepared(rows[2*i]),b=prepared(rows[2*i+1])
 const w=(rnd()<.5?-1:1)*(15+150*rnd())*PI/180
 const {r,i:im}=observe(a,input[0])
 P.transform(a.pair[0],'turn',w-Math.atan2(im,r))
 const common=2*PI*rnd()
 a.pair.forEach(t=>P.transform(t,'turn',common))
 const origin=360*rnd(),ratio=(rnd()<.5?-1:1)*(.95+.1*rnd())
 for(const [name,changes] of Object.entries({
  random:{},plus5:{ratio:1.05},minus5:{ratio:-.95},blocked:{route:'blocked'},
  drift5:{drift:.05},drift5guard:{drift:.05,speedRatio:1.05/.95},
  drift15:{drift:.15},drift15guard:{drift:.15,speedRatio:1.15/.85},
  noise:{threshold:2e-4,noise:()=>1e-4*(2*rnd()-1)},
  severeNoise:{threshold:1e-3,noise:()=>5e-4*(2*rnd()-1)}
 })){
   const p={origin,ratio,...changes}
   record(name,markedLive(a,b,p),w,sign(p.ratio))
 }
}
for(const signed of [1,-1])for(const ratio of [.95,1,1.05])for(let h=0;h<120;h++)for(const a of [15,30,45,60,90,120,135,150,165]){
 const w=(h%2?-1:1)*a*PI/180,R=markedReader()
 for(let j=0;j<150;j++){
   const phi=(h+.41)/2+60*j/(signed*ratio*92)
   R.sample(+mark(phi),+(contact(phi)&&select(cos(w),sin(w),phi)))
 }
 record('static',R.result(),w,signed)
}
console.table(Object.entries(result.tests).map(([name,{trials,correct,erased,bad,directionFail,signFail,widthFail,maxSamples,maxHalfError}])=>({name,trials,correct,erased,bad,directionFail,signFail,widthFail,maxSamples,maxHalfError})))
writeFileSync('orientation.json',JSON.stringify(result,null,2)+'\n')
for(const id of ['random','plus5','minus5','static'])assert.equal(result.tests[id].correct,result.tests[id].trials)
assert.equal(result.tests.blocked.erased,512)
for(const id of ['drift5guard','drift15guard'])assert.equal(result.tests[id].bad,0)
