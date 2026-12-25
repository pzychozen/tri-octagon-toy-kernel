// Optional isolated control. No wire or oscillator links are created in the clock.
import {supports,mod} from './inner-gate.js'
function random(seed){
  let state=seed>>>0
  return ()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296}
}
// Opposite messages share initial state, turn and noise. The classifier only sees y.
export function trial(s,decay,noise,pulse,seed){
  const steps=720,tail=240,pairs=64,cut=steps,read=60
  const rules=['Disconnected','Always','Gate','Shift 30°']
  const test=rules.map(rule=>({rule,during:0,after:0,gap:0,example:[],opens:0}))
  for(let i=0;i<pairs;i++){
    const rng=random(seed+i*2654435761),start=360*rng(),initial=rng()-.5
    const angles=Array.from({length:steps},(_,k)=>mod(start+k/2))
    const mask=angles.map(t=>+supports(s,t).some(x=>x>1e-12))
    const perturb=Array.from({length:steps+tail},()=>noise*(2*rng()-1))
    for(let r=0;r<4;r++){
      let plus=initial,minus=initial,scoreP=0,scoreM=0
      const out=test[r]
      for(let k=0;k<steps+tail;k++){
        const link=k>=cut||!r?0:r===1?1:mask[(k+(r===3?60:0))%steps]
        const magnitude=k<cut&&(!pulse||Math.abs(mod(angles[k],60)-30)<=3)?1:0
        plus=decay*plus+perturb[k]+link*magnitude
        minus=decay*minus+perturb[k]-link*magnitude
        if(k<cut){scoreP+=plus;scoreM+=minus;out.opens+=link}
        if(k===cut+read-1){
          out.after+=(Math.sign(plus)-Math.sign(minus)+2)/4
          out.gap+=plus-minus
        }
        if(i===0)out.example.push({tick:k+1,plus,minus,link,magnitude})
      }
      out.during+=(Math.sign(scoreP)-Math.sign(scoreM)+2)/4
    }
  }
  for(const t of test){
    t.during/=pairs;t.after/=pairs;t.gap/=pairs;t.opens/=steps*pairs
  }
  return {s,decay,noise,pulse,seed,cut,read,pairs,test}
}
