// Grader only. Each episode is a fresh fork, with one default and one
// alternative road. Route choice cannot influence future traffic.
import {rngFor} from '../NGI_05_20261225/continuous/receiver.mjs'
export const worlds=['constant','early','surprise','late','return','solo','transport','cancel','mixed','opposed']
export const seeds={development:5191439,fresh:32096273}
export const histories={development:8,fresh:128}
export function landscape(seed,h){
 const u=rngFor(seed+1103*h+3451)
 const first=42+Math.floor(u()*30)
 const comeback=84+Math.floor(u()*10)
 const reliability=[h%2?.95:.05,h%4<2?.95:.05]
 const events=[]
 for(let t=0;t<128;t++){
   const leader=u()<.5?1:-1
   for(const s of [leader,-leader]){
     const zone=u(),road=u()<.5?1:-1
     // At a tie, success versus failure is independent of the route,
     // source, check and traffic. A suggestion carries no clue about it.
     const tie=zone<.2,both=zone<.1
     const times=[-1,1].map(x=>((tie?both:x===road)?3:7)+Math.floor(3*u()))
     events.push({t,s,tie,road,times,check:road*(u()<.95?1:-1),votes:[u(),u()],flip:u()<.30})
   }
 }
 return {first,comeback,reliability,events}
}
export function situation(h,env,mode,r){
 const e=env.events[r],{t,s,times,tie,road}=e
 const cut=mode==='early'?26:mode==='late'?80:mode==='return'?39:env.first
 const flip=!['constant','transport','cancel'].includes(mode)&&t>=cut&&(mode!=='return'||t<env.comeback)
 const rates=[flip?1-env.reliability[0]:env.reliability[0],env.reliability[1]]
 if(mode==='solo')rates[1]=.5
 if(mode==='opposed')rates[1]=1-rates[0]
 const votes=rates.map((p,i)=>road*(e.votes[i]<p?1:-1))
 if(mode==='opposed')votes[1]=-votes[0]
 const sent=votes[+(s<0)]
 const exposed=s===1&&t>=env.first&&['cancel','transport','mixed'].includes(mode)
 const fault=exposed&&e.flip
 // Two symbolic bit slots, forward and echo. Disagreement requests one
 // clean retransmission and echo. No repeated cost is charged silently.
 const raw=fault?-sent:sent
 const echo=fault&&mode==='cancel'?-raw:raw
 const retry=+(echo!==sent),heard=retry?sent:raw
 return {...e,cut,back:env.comeback,quality:rates[+(s<0)],sent,raw,heard,retry,echo,
    alternative:votes[+(s>0)],conflict:+(votes[0]!==votes[1]),best:tie?0:road,
    changeUseful:+(times[1]<6),stayUseful:+(times[0]<6)}
}
