// Local 042 experiment. The only new link reads two current complex sums together.
import {portalPhysics as P,target} from './portal-math.js'
import {free} from './portal-gate-math.js'
import {pairPhase,relay} from './portal-return.js'
import {wrapped,faceFrames,rngFor} from './portal-mirror.js'
import {geometry} from './cube-math.js'

export const delays=[16,113,4096]
export const outputs={p1:'Panel 1 · coherent',p2:'Panel 2 · coherent',p0:'Panel 0 · coherent',
  native:'Original two links',norm:'One original norm',sum:'Summed powers',parallel:'Same frame on both',flip:'SRG flip · one output'}
export const probes={clean:'Unchanged',swap:'Exchange D between signs',erase:'Erase D',common:'Rotate both together',out:'Block outward',back:'Block return'}
const root=Math.sqrt(3),times=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],conj=([x,y])=>[x,-y]
const power=([x,y])=>x*x+y*y,plus=([x,y],[u,v])=>[x+u,y+v],scale=([x,y],k)=>[k*x,k*y]
const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0)
const balance=s=>[s.x.reduce((a,b)=>a+b)/root,s.y.reduce((a,b)=>a+b)/root]
const size=v=>Math.hypot(...v)
const unit=v=>scale(v,1/size(v))
const angle=([x,y])=>Math.atan2(y,x)
export function panelMap(F,theta=90){
  const frames=faceFrames(geometry(F,'contact',.84,theta,.5).layers[0])
  const axes=F.panels.map(p=>p.n)
  // Coordinate change from the panel-0 tangent in each outward frame.
  // A common phase convention at panel 0 is an explicit registration choice.
  const chart=(frame,n)=>unit([dot(n,frame.u),dot(n,frame.v)])
  const rotations=frames.map(f=>axes.map(n=>times(chart(f,axes[0]),conj(chart(f,n)))))
  const weights=axes.map((n,k)=>unit(times(rotations[1][k],conj(rotations[0][k]))))
  const measured=axes.map(n=>unit(times(n,conj(axes[0]))))
  const err=Math.max(...weights.map((z,j)=>size(plus(z,scale(measured[j],-1)))))
  if(err>1e-12||size(weights.reduce(plus))>1e-12||weights[1][1]<0)throw Error('Unexpected panel registration')
  return {axes,rotations,weights,err}
}
export function readPanels(src,map){
  const [a,b]=src.map(balance),magnitudes=[size(a),size(b)]
  const powers=map.weights.map(w=>power(plus(a,times(w,b)))/3)
  const cross=times(a,conj(b)),recovered=map.weights.map((w,i)=>scale(w,powers[i])).reduce(plus)
  const energy=power(a)+power(b),sum=powers.reduce((x,y)=>x+y)
  const valid=Math.min(...magnitudes)>1e-12
  return {a,b,magnitudes,powers,energy,sum,cross,recovered,valid,
    phase:valid?angle(cross):null,fromPower:valid?angle(recovered):null,
    crossError:size(plus(cross,scale(recovered,-1))),powerError:Math.abs(sum-energy)}
}
export function preparePanel(rows,plan,clock,sign,cut=false,waits=delays){
  // relay captures deep copies before the existing baseline exchange.
  return relay(rows,plan,sign,{clock,cut},true,waits).map(r=>({
    wait:r.wait,src:r.outerStates,dest:r.saved,baseline:[r.atClose,r.inner]
  }))
}
export function intervene(src,probe,other,rotation){
  const pair=src.map(P.copy)
  if(probe==='swap'||probe==='erase'){
    const desired=probe==='erase'?0:pairPhase(other)
    const d=.5*wrapped(desired-pairPhase(src))
    P.transform(pair[0],'turn',d);P.transform(pair[1],'turn',-d)
  }
  if(probe==='common')for(const s of pair)P.transform(s,'turn',rotation)
  return pair
}
function amplitude(mode,src,map){
  if(mode==='norm')return P.norm(src[0])
  const [a,b]=src.map(balance)
  if(mode==='sum')return Math.sqrt(power(a)+power(b))
  if(mode==='flip'){
    const beta=Math.PI*.244
    return size(plus(scale(a,Math.cos(beta)),times([0,-Math.sin(beta)],b)))
  }
  const w=mode==='parallel'?[1,0]:map.weights[Number(mode[1])]
  return size(plus(a,times(w,b)))/root
}
export function randomInput(seed){
  const rand=rngFor(seed),z=()=>Math.sqrt(-2*Math.log(1-rand()))*Math.cos(2*Math.PI*rand())
  return {angle:2*Math.PI*rand(),u:z(),v:z(),meter:z(),rho:Array.from({length:7},z)}
}
// No decoder, message, bearing or comparison state is accessible to this link.
export function sendPanel(src,reset,plan,map,mode,{blocked=false,random,noise=0,save=false}={}){
  const outer=src.map(P.copy),inner=reset.map(P.copy),tape=[]
  let first
  for(const [j,tick] of plan.incoming.entries()){
    const q=mode==='native'?null:amplitude(mode,outer,map)
    const signal=q==null?null:Math.min(1,Math.max(0,q/(1+q)+(noise?noise*random.rho[j]:0)))
    const used=[]
    for(const [k,s] of inner.entries()){
      const rho=signal??P.rho(outer[k])
      const p=tick.enabled&&!blocked?(q==null?P.gate(outer[k].h):1):0
      const gain=.03*p*P.gate(s.h)*(rho-.5)
      if(save)used.push({rho,p,gain})
      if(!j&&!k)first=rho
      P.step(s,gain,-(s.h-target)*(.3+.1*p),.8,'Z')
    }
    if(save)tape.push({theta:tick.theta,q,used})
    for(const s of outer)free(s,'Z')
  }
  const close=pairPhase(inner)
  for(let i=0;i<256;i++)for(const s of inner)free(s,'Z')
  return {first,close,late:pairPhase(inner),...(save?{tape,inner}:{})}
}
export function panelTrial(F,plan,rows,clock,sign,wait,mode,probe){
  const prep=s=>preparePanel(rows,plan,clock,s,probe==='out',[wait])[0]
  const a=prep(sign),map=panelMap(F)
  const src=intervene(a.src,probe,probe==='swap'?prep(-sign).src:null,Math.PI*rows[0].donor)
  return {map,src,reset:a.dest,read:readPanels(src,map),
    ...sendPanel(src,a.dest,plan,map,mode,{blocked:probe==='back',save:true})}
}
