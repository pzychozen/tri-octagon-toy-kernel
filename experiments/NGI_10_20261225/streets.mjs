// Locked outside decide.mjs. Same exogenous draws across all policies.
// A+ means following A is normally optimal. b is the *observed* signed vote.
export const banks={training:72821001,test:384910027,online:241126733,practice:8793429}
export const forks=['lasting','brief','outage','steady']
export function rng(seed){
 let x=seed>>>0
 return ()=>{
   x=(x+0x6D2B79F5)>>>0
   let z=x; z=Math.imul(z^(z>>>15),z|1)
   z^=z+Math.imul(z^(z>>>7),z|61)
   return ((z^(z>>>14))>>>0)/4294967296
 }
}
export function draw(bank,h){
 const u=rng(bank+7919*h),coin=()=>u()<.5?1:-1
 const N=112+Math.floor(u()*48),cut=56+Math.floor(24*u())
 const dirs=[coin(),coin()],events=[]
 for(let t=0;t<N;t++){
   const first=+(u()<.5)
   for(const k of [first,1-first]){
     events.push({k,t,d:t-cut,dir:dirs[k],a:coin(),traffic:u(),correct:u()<.95,
       accuracy:u(),tie:coin(),sensor:u()})
   }
 }
 return {N,cut,dirs,events}
}
export function street(e,fork,acc,natural=false){
 const affected=!e.k&&fork!=='steady'&&e.d>=0
 const challenge=affected&&e.d<4
 const forced=!natural&&challenge
 const outage=affected&&fork==='outage'&&e.d>=4&&e.d<12
 const target=e.dir*(challenge||(affected&&fork==='lasting')?-1:1)
 const unique=!outage&&(forced||e.traffic>=.2)
 const both=!outage&&!forced&&e.traffic<.1
 const good=unique?e.a*target*(forced||e.correct?1:-1):0
 const cue=unique?good*(e.accuracy<acc?1:-1):e.tie
 const flag=e.sensor<(!unique&&!both?.90:.02)
 return {a:e.a,good,both,cue,flag,target}
}
