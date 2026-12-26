// Isolated continuation of NGI 05. No implementation in the Lab is changed.
// The receiver functions get only the signal and one flag. The named slots
// below are explicit, privileged addressable controls.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL,fileURLToPath} from 'node:url'
const root=resolve(process.argv[2]??fileURLToPath(new URL('../../..',import.meta.url)),'notebook')
const lab=file=>import(pathToFileURL(resolve(root,'TriOcta_Lab/web',file+'.js')).href)
const {portalPhysics:P}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {receiverPair,rngFor,startRows}=await lab('portal-mirror')
const {frame}=await lab('cube-math')
const {panelMap,readPanels}=await lab('portal-panel')
const geometry=JSON.parse(readFileSync(resolve(root,'043_Monster_Cube/geometry.json')))
const panel=panelMap(frame({vertices:geometry.shell,faces:geometry.faces}))
const pi=Math.PI, half=pi/2, id=[[1,0],[0,1]]
// adapt/shapes.json, runs[key=learn].basis, frozen BEFORE starting any learner.
const calibrated=[[.8828125,-.2435696448143734],[-.2435696448143734,1.1171875]]
export const input=[panel.weights[0],panel.weights[2]]
export {rngFor,startRows}
export const degree=pi/180
export const scale=([a,b],x)=>[a*x,b*x]
export const times=([a,b],[x,y])=>[a*x-b*y,a*y+b*x]
export const rotate=(z,theta)=>times(z,[Math.cos(theta),Math.sin(theta)])
const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
const dot=([a,b],[x,y])=>a*x+b*y
const mag=([a,b])=>Math.hypot(a,b)
const unit=v=>scale(v,1/mag(v))
const apply=([[a,b],[c,d]],[x,y])=>[a*x+c*y,b*x+d*y]
export function aspect([[a,b],[c,d]]){
  const t=a*a+b*b+c*c+d*d,u=a*d-b*c
  assert(u>0)
  return (t+Math.sqrt(Math.max(0,t*t-4*u*u)))/(2*u)
}
// 05 local half-shrink, with an added veto on excessive aspect. Equal
// rescaling fixes determinant 1, so neither unnormalized gain can vanish.
function bounded(T,z){
  const axis=unit(apply(T,z))
  const [[a,b],[c,d]]=T.map(([x,y])=>{
    const s=dot([x,y],axis)/2
    return [x-s*axis[0],y-s*axis[1]]
  })
  const K=1/Math.sqrt(a*d-b*c)
  const next=[[K*a,K*b],[K*c,K*d]]
  return aspect(next)<=3?next:T
}

export const methods=[
  'fixed','calibrated','squeeze_error','squeeze_reassigned','squeeze_always',
  'arc','arc_guard','arc_reassigned','arc_always','arc_no_width','slots2','slots4'
]
export function make(method,row,bearing){
  if(method.startsWith('slots'))return {method,slots:Array(+method.at(-1)).fill(1)}
  const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
  P.transform(two,'turn',bearing)
  const state={method,pair:[one,two],T:method==='calibrated'?calibrated:id,width:null}
  advance(state,128)
  return state
}
export function advance(state,n,monitor){
  if(state.slots)return
  for(let i=0;i<n;i++){
    for(const face of state.pair)free(face,'Z')
    if(monitor)monitor()
  }
  for(const face of state.pair)assert.equal(face.m,0)
}
// Live three-power measurement. Caller controls magnitude and sign once.
export function observe(state,z){
  const v=scale(unit(apply(state.T,z)),mag(z))
  const weights=panel.weights.map(w=>times(w,v))
  const powers=readPanels(state.pair,{weights}).powers
  const [p0,p1,p2]=powers
  const r=p0-(p1+p2)/2, i=Math.sqrt(3)*(p1-p2)/2
  const gain=r/Math.hypot(r,i)
  const response=Math.abs(r)<1e-10?0:Math.sign(r)
  assert(Number.isFinite(gain))
  return {powers,r,i,gain,response}
}
// Converts exactly one signed lesson and one correctness flag into an
// admissible semicircle. No target label, cue ID or old exemplars enter.
// r+i*i_unit = C * conjugate(z). Multiplying by predicted sign and
// the flag puts the allowed direction at offset d from the current phase.
function align(s,o,flag){
  const sense=o.response*(flag?-1:1)
  const d=wrap(-Math.atan2(sense*o.i,sense*o.r))
  const w=s.width
  let turn=d, next=half, reject=false
  if(w!==null){
    const lo=Math.max(-w,d-half), hi=Math.min(w,d+half)
    const min=s.method==='arc_guard'?5*degree:1e-10
    next=(hi-lo)/2
    reject=next<min
    turn=(lo+hi)/2
  }
  if(!reject){
    P.transform(s.pair[0],'turn',turn)
    s.width=s.method==='arc_no_width'?half:next
  }
  return {flag,d,turn:reject?0:turn,reject}
}
export function present(s,z,o,wrong,placebo){
  assert(o.response!==0)
  if(s.method.startsWith('arc'))return align(s,o,wrong)
  // 04 reflection on actual mistakes is shared by all shape conditions.
  const turn=wrong?wrap(pi-2*Math.atan2(o.i,o.r)):0
  if(wrong)P.transform(s.pair[0],'turn',turn)
  let flag=null
  if(s.method.startsWith('squeeze')){
    flag=s.method==='squeeze_reassigned'?placebo:s.method==='squeeze_always'?true:wrong
    if(flag)s.T=bounded(s.T,z)
  }
  return {flag,turn,reject:false}
}
export const slot=(s,k)=>k%s.slots.length
export function slotRead(s,k,t){
  const response=s.slots[slot(s,k)]*Math.sign(t)
  return {response,gain:response}
}
export function slotWrite(s,k,wrong){
  if(wrong)s.slots[slot(s,k)]*=-1
  return {turn:0,reject:false}
}
