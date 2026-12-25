// Four independent triads. Gated one-way writes. Only rho and proximity cross a link.
import {portalPhysics as P,target} from './portal-math.js'
import {free,schedule,standard} from './portal-gate-math.js'
import {receiverPair,wrapped,startRows} from './portal-mirror.js'
import {gate} from './inner-gate.js'
export const waits=[0,1,4,16,60,113,128,256,1024,4096]
export function windows(F){
  const outgoing=schedule(F,standard()).steps
  const incoming=outgoing.map(q=>{
    const theta=q.theta+60,panels=gate(F,.84,theta).panels
    return {theta,enabled:!!panels[0].count,flags:panels.map(a=>a.active)}
  })
  return {outgoing,incoming}
}
// One angular speed throughout. Sample the entire turn segment, including misses.
export function spinning(F,speed,offset=0){
  const ticks=60/speed
  if(!Number.isInteger(ticks))throw Error('Expected a whole number of ticks per 60°')
  const scan=[]
  for(let i=-Math.floor(ticks/2);i<=ticks+Math.floor(ticks/2);i++){
    const theta=30+offset+i*speed,panels=gate(F,.84,theta).panels
    scan.push({i,theta,enabled:!!panels[0].count,flags:panels.map(p=>p.active)})
  }
  const outgoing=scan.filter(q=>q.enabled&&q.theta<60),incoming=scan.filter(q=>q.enabled&&q.theta>=60)
  const wait=outgoing.length&&incoming.length?incoming[0].i-outgoing.at(-1).i-1:null
  return {speed,offset,outgoing,incoming,wait}
}
export const pairPhase=([a,b])=>wrapped(P.angle(a)-P.angle(b))
export const broadcast=pair=>pair.flatMap(a=>[P.rho(a),P.gate(a.h)])
const cfg={clock:'sync',pose:'mirror',width:0,arm:'N'}
function pair(row,clock){
  const {one,two}=receiverPair({...cfg,clock},row)
  return [one,two]
}
export function returnRows(seed){
  const a=startRows(seed),b=startRows(seed+1),c=startRows(seed+2)
  return a.map((r,i)=>[r,b[i],c[i]])
}
function contact(src,dest,steps,blocked,freeze){
  const tape=[]
  for(const step of steps){
    const signal=broadcast(src)
    tape.push(signal)
    for(const [i,s] of dest.entries()){
      const rho=freeze==='rho'?.65:signal[2*i]
      const p=step.enabled&&!blocked?(freeze==='prox'?1:signal[2*i+1]):0
      P.step(s,.03*p*P.gate(s.h)*(rho-.5),-(s.h-target)*(.3+.1*p),.8,'Z')
    }
    for(const s of src)free(s,'Z')
  }
  return tape
}
export function relay(rows,plan,sign,{clock='sync',message='norm',blocked=false,cut=false,erase=false,freeze}={},capture=false,delays=waits){
  // For synchronized starts, reset counters to a new common residue for the
  // return, taken from the outer clock alone (never dependent on the message).
  const [a,b,c]=rows,donors=pair(a,clock),outer=pair({...b,b:clock==='sync'?a.b:b.b},clock)
  for(const s of donors)P.transform(s,message==='norm'?'scale':'turn',sign*(message==='norm'?.01:.025))
  const init=capture?donors.map(P.copy):null
  contact(donors,outer,plan.outgoing,cut)
  let last=0
  return delays.map(wait=>{
    for(;last<wait;last++)for(const s of outer)free(s,'Z')
    // Independent forks from the outbound run. No argument from the old sender.
    const receiver=pair({...c,b:clock==='sync'?outer[0].counter%4:c.b},clock)
    const saved=capture?receiver.map(P.copy):null
    const echo=outer.map(P.copy)
    // Equalize both collective angles while preserving each internal shape.
    if(erase)for(const s of echo)P.transform(s,'turn',-P.angle(s))
    const tape=contact(echo,receiver,plan.incoming,blocked,freeze)
    const atClose=pairPhase(receiver)
    for(let i=0;i<256;i++)for(const s of receiver)free(s,'Z')
    return {wait,outer:pairPhase(outer),tape,atClose,inner:pairPhase(receiver),
      ...(capture?{init,saved,outerStates:outer.map(P.copy),final:receiver.map(P.copy)}:{})}
  })
}
export function contrast(q,p){
  const max=k=>Math.max(0,...q.tape.map((t,i)=>Math.max(...[k,k+2].map(j=>Math.abs(t[j]-p.tape[i][j])))))
  return {outer:wrapped(q.outer-p.outer),rho:max(0),proximity:max(1),
    atClose:wrapped(q.atClose-p.atClose),inner:wrapped(q.inner-p.inner)}
}
