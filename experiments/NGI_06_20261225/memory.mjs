// Standalone learner. Inputs are the presented vector, a single error bit and
// optionally a block flag. Only the selected primary index is supplied at edit.
import {make,observe,advance,input,degree,aspect} from '../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../notebook/TriOcta_Lab/web/portal-math.js'
const pi=Math.PI, half=pi/2, tol=1e-10
const I=[[1,0],[0,1]], [X,Y]=input
export const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
export const angle=([x,y])=>Math.atan2(y,x)
const unit=t=>[Math.cos(t),Math.sin(t)]
const dot=([a,b],[x,y])=>a*x+b*y
const det=([a,b],[x,y])=>a*y-b*x
const plus=([a,b],[c,d],r=1,s=1)=>[r*a+s*c,r*b+s*d]
const apply=(T,[x,y])=>plus(T[0],T[1],x,y)
const rot=(face,delta)=>P.transform(face,'turn',wrap(delta))
const phi=({r,i})=>{if(Math.hypot(r,i)<1e-10)throw Error('unresolved carrier');return Math.atan2(i,r)}
// Three powers, using the registered 042 panels. No absolute phase access.
export const rel=(a,b)=>phi(observe({pair:[a,b],T:I},X))
const mid=([lo,hi])=>(lo+hi)/2
export function ordered(l,r){
  const d=wrap(r-l)
  return [l,l+(d<0?d+2*pi:d)]
}
export function intersect(a,b){
  if(!a)return b
  if(!b)return a
  const k=2*pi*Math.round((mid(a)-mid(b))/(2*pi))
  const l=Math.max(a[0],b[0]+k),r=Math.min(a[1],b[1]+k)
  return l+tol<r?[l,r]:null
}
const arc=t=>[t-half,t+half]
const accepted=(A,t)=>!A||Math.abs(wrap(t-mid(A)))<(A[1]-A[0])/2-tol

export function start(row,bearing,inside,offset,kind){
  const pair=make('fixed',row,bearing).pair
  const inner=['edges','bridge','width'].includes(kind)?make('fixed',inside,offset).pair:null
  return {pair,inner,T:I,kind,block:0}
}
export function tick(s,n){
  advance(s,n)
  if(s.inner)advance({pair:s.inner},n)
}
export function recall(s){
  if(s.kind==='numbers')return [s.l,s.r]
  const [a,b]=s.inner
  if(s.kind==='width'){
    const t=rel(a,b)
    return [t-s.w,t+s.w]
  }
  if(s.kind==='bridge'){
    const l=rel(a,s.pair[1])
    return ordered(l,l+rel(b,a))
  }
  // A shared orientation reference is a new cross-clock measurement.
  // This is the only access to the two live edge registers at edit.
  return ordered(rel(a,s.pair[1]),rel(b,s.pair[1]))
}
function store(s,A){
  if(s.kind==='numbers'){[s.l,s.r]=A;return}
  const [a,b]=s.inner
  if(s.kind==='width'){
    rot(a,mid(A)-rel(a,b));s.w=(A[1]-A[0])/2
  }else if(s.kind==='bridge'){
    rot(a,A[0]-rel(a,s.pair[1]))
    rot(b,A[1]-A[0]-rel(b,a))
  }else{
    rot(a,A[0]-rel(a,s.pair[1]));rot(b,A[1]-rel(b,s.pair[1]))
  }
}
export function infer(z,threshold=1e-8){
  return Math.min(...input.map(u=>Math.abs(det(u,z))/Math.hypot(...z)))<=Math.sin(threshold)?1:2
}
function known(s){
  const signs=input.map(u=>observe(s,u).response)
  if(signs.includes(0))return null
  return intersect(...input.map((u,i)=>arc(angle(u)+(signs[i]<0?pi:0))))
}
// During enrolment the map is the identity. The two fixed, editable
// constraints can be recovered from current signs on their known axes.
export function teach(s,z,wrong,flag,threshold){
  const next=flag??infer(z,threshold)
  if(s.block>next || (!s.block&&next===2))return 'boundary'
  const direction=observe(s,z).response*(wrong?-1:1)
  if(!direction)return 'blank'
  const constraint=arc(angle(z)+(direction<0?pi:0))
  const old=s.block===next?recall(s):null
  const updated=intersect(old,constraint)
  if(!updated)return 'conflict'
  const primary=next===1?null:known(s)
  if(next===2&&!primary)return 'blank'
  const combined=next===1?updated:intersect(primary,updated)
  if(!combined)return 'conflict'
  // No stored examples. Once block 2 begins only its arc is written.
  store(s,updated)
  s.block=next
  rot(s.pair[0],mid(combined)-rel(...s.pair))
  return 'ok'
}
export function finish(s){
  if(s.block!==2)return false
  delete s.block
  return true
}

// Determinant-one map, represented as columns. q sets the angle; r sets
// the relative column lengths in the two-cue basis.
const c=dot(X,Y),k=det(X,Y), bis=unit(angle(plus(X,Y)))
function map(d,r){
  const q=Math.sqrt((1+d)*(1-c)/((1-d)*(1+c)))
  const f=Math.sqrt(r)
  const T=I.map(u=>{
    const v=plus(X,Y,f*det(u,Y)/k,det(X,u)/k/f)
    return plus(v,bis,1/Math.sqrt(q),(q-1)*dot(v,bis)/Math.sqrt(q))
  })
  return {T,q}
}
function axis(g,h){
  return [(g*Y[1]-h*X[1])/k,(h*X[0]-g*Y[0])/k]
}
// Under the target gains, the input sign normal is a positive multiple of
// r*A + B. Intersect half-planes without reconstructing any previous cue.
export function range(a,b,d,cap,arcLater,guard=0){
  const span=Math.sqrt((1-c*c)*(1-d*d))
  if(!(span>1e-12))return null
  const K=cap===Infinity?Infinity:(cap+1/cap)*span+2*c*d
  if(K<2-1e-11)return null
  const high=(Math.max(K,2)+Math.sqrt(Math.max(0,K*K-4)))/2
  let lo=1/high,hi=high
  const A=axis(a,0), B=axis(0,b)
  const valid=arcLater?[arcLater]:[]
  if(guard)valid.push(...input.map((u,i)=>arc(angle(u)+([a,b][i]<0?pi:0))))
  const planes=[]
  for(const [l,r] of valid){
    if(r-l<=2*guard || r-l>pi+1e-8)return null
    for(const f of [v=>det(unit(l+guard),v),v=>det(v,unit(r-guard))]){
      const x=f(A),y=f(B)
      planes.push([x,y])
      if(x>0)lo=Math.max(lo,-y/x)
      if(x<0)hi=Math.min(hi,-y/x)
      if(x===0&&y<=0)return null
    }
  }
  if(lo>hi+1e-11)return null
  const pass=r=>planes.every(([x,y])=>x*r+y>tol*Math.hypot(...plus(A,B,r)))
  const r=pass(1)&&lo<=1+1e-12&&hi>=1-1e-12?1:
    lo===0?hi/2:hi===Infinity?2*lo:Math.sqrt(lo*hi)
  if(!Number.isFinite(r)||!(r>0)||!pass(r))return null
  return {lo,hi,r}
}
// The current state serves every query until a candidate passes the test.
// Analytical planning uses transient numbers, never an oscillator copy.
export function propose(s,j,allowed,{cap=Infinity,guard=0,both=false}={}){
  const before=input.map(u=>observe(s,u))
  if(before.some(o=>!o.response))return null
  const [a,b]=before.map((o,i)=>i===j?-o.gain:o.gain)
  const u=apply(s.T,X),v=apply(s.T,Y)
  const d=-dot(u,v)/(Math.hypot(...u)*Math.hypot(...v))
  const choices=both?[d,2*a*b-d]:[d]
  const options=[]
  for(const [branch,cos] of choices.entries()){
    const R=range(a,b,cos,cap,allowed,guard)
    if(!R)continue
    const {T,q}=map(cos,R.r),aspectRatio=aspect(T)
    if(aspectRatio>cap+1e-8||Math.abs(det(...T)-1)>1e-8)continue
    const phiTarget=angle(apply(T,X))+Math.atan2(Math.sign(k)*(b-cos*a)/Math.sqrt(1-cos*cos),a)
    const predicted=input.map(w=>Math.cos(phiTarget-angle(apply(T,w))))
    if(Math.max(Math.abs(predicted[0]-a),Math.abs(predicted[1]-b))>1e-10)continue
    const normal=angle(T.map(w=>dot(w,unit(phiTarget))))
    if(!accepted(allowed,normal))continue
    const delta=wrap(phiTarget-rel(...s.pair))
    options.push({T,q,aspect:aspectRatio,branch,normal,delta,...R})
  }
  return options.sort((x,y)=>x.aspect-y.aspect)[0]??null
}
export function commit(s,request,turnError=0){
  if(request){s.T=request.T;rot(s.pair[0],request.delta+turnError)}
}
export {X,Y,input,degree,observe,aspect}
