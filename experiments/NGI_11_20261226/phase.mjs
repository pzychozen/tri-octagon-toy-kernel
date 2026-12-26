// Three-face diagnostic replay. Two moving inspector angles, one shared
// registered reference. A separate numerical monitor carries the correlation.
// This is not the guarded packet transport experiment.
import {move,local,wrap} from '../NGI_08_20261225/reader.mjs'
import {make,advance,startRows} from '../NGI_05_20261225/continuous/receiver.mjs'
import {detect} from './motion.mjs'
import {rng,save,csv} from './common.mjs'
import assert from 'node:assert/strict'
const {PI,sin,cos,abs,max}=Math
const rows=[],obs=[],tally={purchases:0,misses:0,travel:0,readings:0,maxDiff:0,maxOther:0,
 agreements:0,shared:0,independent:0}
for(const name of ['shared','independent'])for(let h=0;h<8;h++){
 const f=startRows(102932+47*h,3).map(row=>make('fixed',row,0).pair[0])
 const read=i=>{tally.readings++;return local([f[i+1],f[0]])}
 for(let k=0;k<2;k++)move(f[k+1],wrap(PI/6-read(k)))
 const q=rng(890773+1079*h),angle=[PI/6,PI/6],spin=rng(9522+h)
 const live=[[],[]],numeric=[[],[]]
 for(let w=0;w<32;w++){
   const rates=[q()<.5?.95:.70,q()<.5?.95:.70]
   for(const k of [0,1]){
     const u=rng(87329082+h*193+33469*w+2339731*k)
     for(let j=0;j<48;j++){
       const D=u()<.5?1:-1,land=u(),unique=land>=.2,G=D*(u()<.95?1:-1)
       const C=unique?G*(u()<rates[name==='shared'?0:k]?1:-1):u()<.5?1:-1
       const Y=+(unique?C===G:land<.1)
       // The only data to the update are D, C and Y.
       const H=D*C,Z=H*(2*Y-1),theta=read(k),idle=read(1-k)
       const delta=(H*cos(theta)-Z*sin(theta))/64
       move(f[k+1],delta)
       angle[k]+=D*C*(cos(angle[k])-(2*Y-1)*sin(angle[k]))/64
       const rotation=2*PI*spin()-PI
       for(const face of f)move(face,rotation)
       advance({pair:f},4096)
       tally.purchases++;tally.travel+=abs(delta);tally.misses+=unique&&!Y
       tally.maxDiff=max(tally.maxDiff,abs(wrap(angle[k]-read(k))))
       tally.maxOther=max(tally.maxOther,abs(wrap(read(1-k)-idle)))
     }
   }
   for(const k of [0,1]){live[k].push(read(k));numeric[k].push(angle[k])}
   obs.push({name,h,w,A:live[0][w],B:live[1][w]})
 }
 const actual=detect(...live),ref=detect(...numeric)
 assert.equal(actual.share,ref.share);assert(abs(actual.score-ref.score)<1e-10)
 rows.push({name,h,measured:actual.score,reference:ref.score,pass:actual.share})
 tally.agreements++;tally[name]+=actual.share
}
assert(tally.maxDiff<1e-10&&tally.maxOther<1e-10)
csv('phase',obs);save('phase',{tally,rows});console.log(tally)
