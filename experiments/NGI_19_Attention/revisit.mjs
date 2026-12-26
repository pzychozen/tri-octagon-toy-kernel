// Final cohort. Test a rolling one-of-six opportunity with previously heard
// destination letters. No rerun with the other sign enters the controller.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {loadPair,calendar,replay} from './route.mjs'
const dir=process.argv[2]
const rows=[],story=[],log=[]
function store(stem,data){
 const url=new URL(stem+'.csv',import.meta.url),cols=Object.keys(data[0])
 const out=[cols,...data.map(r=>cols.map(c=>r[c]))].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(url,out)
 else assert(readFileSync(url,'utf8').replaceAll('\r','')===out)
 console.log(stem,data.length)
}
const policies=['none','scheduled','pole','cue','joint','sham','early','late','oneQ','meeting','quiet','quietQ','quietJoint','quietPole','quietSham','quietFixed']
function test(C,base,rule,mode,otherQ){
 let turn=-1,used=false,eligible=0,checks=0,launches=0,collisions=0
 const probes=[]
 function visit(x){
   if(mode==='none')return false
   const k=Math.floor(x.t/12)
   if(k!==turn){turn=k;used=false}
   // Only previously heard alternative destinations with at least eight
   // matured source flights since last access may be revisited.
   if(x.gapAge<8||used)return false
   const slot=Math.floor(x.t%12/2)
   if(mode==='early'?slot!==0:mode==='late'?slot!==5:mode!=='oneQ'&&slot!==k%6)return false
   if(mode.startsWith('quiet')&&(!x.heard||x.miss<8))return false
   eligible++
   if(mode==='meeting'&&!x.meeting)return false
   if(mode==='quietFixed'&&(eligible+83*C.seed)%157!==0)return false
   if(['joint','pole','quietJoint','quietPole'].includes(mode)&&x.same)return false
   if(['joint','cue','oneQ','sham','quietQ','quietJoint','quietSham'].includes(mode)){
      checks++
      if(mode==='sham'||mode==='quietSham'?otherQ[x.t]<.99:!x.high)return false
   }
   used=true
   probes.push(x)
   launches++
   if(x.meeting)collisions++
   return true
 }
 const a=base.counts,B=mode==='none'?base:replay(C,rule,-1,false,visit),b=B.counts
 assert.equal(a.sent,b.sent);assert.equal(launches,b.override)
 let hits=0,found=0,falseAlarms=0,gains=0,losses=0,missed=0,flown=0
 for(const x of probes){
   const v=C.F[x.t+C.delay]
   if(!v)continue
   flown++
   const success=!!(v.mask&(1<<(1-x.sign))),ordinary=!!(v.mask&(1<<x.sign))
   hits+=+success;found+=+(success&&v.own);falseAlarms+=+(success&&v.foreign)
   gains+=+(success&&!ordinary&&v.own);losses+=+(!success&&ordinary&&v.own)
   if(mode==='quietJoint'&&rule==='align'&&C.origin===30&&C.delay===15){
      log.push({seed:C.seed,t:x.t,arrival:x.t+C.delay,slot:Math.floor(x.t%12/2),source:x.s,letter:x.j,alternative:(x.j+1+x.sign)%3,
       gapAge:x.gapAge,miss:x.miss,Q:x.Q,opposite:+!x.same,sameGap:+x.meeting,ordinary:+ordinary,success:+success,own:+(success&&v.own),foreign:+(success&&v.foreign)})
   }
   // This is an immediate comparison on this run, holding earlier choices fixed.
 }
 for(let t=C.delay;t<C.F.length;t++){
   const v=C.F[t];if(v.mask&&v.own&&!(v.mask&(1<<B.depart[t-C.delay])))missed++
 }
 rows.push({seed:C.seed,delay:C.delay,origin:C.origin,rule,mode,eligible,checks,launches,flown,collisions,hits,found,falseAlarms,gains,losses,allSent:b.sent,due:b.due,contact:b.contact,own:b.own,foreign:b.foreign,missed,netOwn:b.own-a.own,netForeign:b.foreign-a.foreign,netContact:b.contact-a.contact,netFlips:b.flips-a.flips})
}
function witnesses(C,rule){
 const base=replay(C,rule,-1,true)
 const state=[0,0]
 for(const v of base.visits){
   const change=state[v.s]!==v.sign;state[v.s]=v.sign
   if(!change||!v.heard||v.miss<8)continue
   const w=C.F[v.t+C.delay]
   if(!w?.own||!(w.mask&(1<<v.sign))||w.mask&(1<<(1-v.sign)))continue
   const x={seed:C.seed,rule,launch:v.t,arrival:v.t+C.delay,source:v.s,letter:v.j,destination:(v.j+2-v.sign)%3,misses:v.miss,Q:v.Q,sign:v.sign,meeting:+v.meeting,foreign:+w.foreign}
   assert.equal(x.meeting,1)
   story.push(x)
 }
}
for(const seed of [24,8166,...Array.from({length:128},(_,i)=>10100+i),...Array.from({length:64},(_,i)=>6164+i),...Array.from({length:128},(_,i)=>12100+i)]){
 const pair=loadPair(dir,seed)
 const otherQ=pair.other.omega.map(v=>{const c=((v[0]+v[2]+v[4])**2+(v[1]+v[3]+v[5])**2)/3;return (2*c-1)**2})
 for(const [delay,origin] of [[15,30],[13,30],[17,30],[15,0]]){
    const C=calendar(pair,delay,origin)
    for(const rule of ['align','local','always']){
      const base=replay(C,rule)
      for(const mode of policies)test(C,base,rule,mode,otherQ)
    }
 }
}
for(const seed of [...Array.from({length:128},(_,i)=>8110+i),...Array.from({length:128},(_,i)=>9100+i)]){
 const pair=loadPair(dir,seed)
 const C=calendar(pair,15,30)
 for(const rule of ['reopen','always'])witnesses(C,rule)
}
store('wake-log',log);store('revisit',rows);store('legal',story)
