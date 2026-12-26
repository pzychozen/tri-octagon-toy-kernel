// Aligned, fixed-scale return path. Each full exchange uses three successive
// contact opportunities. The clocks are never reset and the return consists
// only of the measured integer and edge, held transiently by the listener.
import {contact,shutter,observer,select} from './local.mjs'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
const {PI,cos,sin}=Math
const unready={k:null,sign:0}
function hold(a,b,theta,enabled,blocked){
  const {h,v}=b[0]
  link(a[0],b[0],enabled&&!blocked,'spring')
  free(a[1],'Z');free(b[1],'Z')
  return springSignal(h,v,b[0].v,b[0].z)
}
function decode(q,L,slip){
  const count=q.count+slip
  if(!q.sign||count<=0||count>=L)return {count,...unready}
  return {count,k:PI*count/(2*L),sign:q.sign}
}
const theta=(n,L,dir)=>dir>0?15+30*(n+.5)/L:45-30*(n+.5)/L
// Optional second experiment. Change the return length only, retaining
// the edge. No additional time, scale control or persistent face variable.
export function returnCount(c,s,L=25){
  if(![25,75,255].includes(L))throw Error('unsupported return grid')
  if(!Number.isInteger(c)||c<=0||c>=L||Math.abs(s)!==1)return null
  return 1+(5*(c-1)+(s<0?(L-1)/2:0))%(L-1)
}
export function echo(inner,outer,{levels=25,forwardSlip=0,returnSlip=0,forwardSpin=1,returnSpin=1,
    blockForward=false,blockReverse=false,blockGrant=false,distinct=false}={}){
  if(!Number.isInteger(levels)||levels<2)throw Error('levels must be an integer >=2')
  const a=inner.pair??inner,b=outer.pair??outer,L=levels
  // Opening 1. Direct phase projection on A and local force count on B.
  const primary=observer(L)
  for(let n=0;n<2*L;n++){
    const t=theta(n,L,forwardSpin)
    primary.sample(n,hold(a,b,t,shutter(a,t),blockForward))
  }
  const request=decode(primary.decode(),L,forwardSlip)
  // Opening 2. Return the measured signed duration without placing it in
  // either oscillator. A recomputes its own pattern at nominal sample points.
  const reverse=observer(L),check=observer(L)
  const encode=q=>distinct?returnCount(q.count,q.sign,L):q.count
  const sentBack=request.k===null?0:encode(request)
  const phase=request.k===null?0:distinct?PI*sentBack*request.sign/L:2*request.k*request.sign
  for(let n=0;n<2*L;n++){
    const t=60+theta(n,L,returnSpin)
    const bit=request.k!==null&&contact(t)&&select(cos(phase),sin(phase),t)
    check.sample(n,+shutter(a,60+theta(n,L,1)))
    reverse.sample(n,hold(b,a,t,bit,blockReverse))
  }
  const returned=decode(reverse.decode(),L,returnSlip),now=check.decode()
  const agree=returned.sign!==0&&returned.sign===now.sign&&returned.count===encode(now)
  // Opening 3. A full reference pulse means agree. No pulse, partial pulse
  // or unresolved echo keeps the prior state. No response is inferred from silence.
  const receipt=observer(L)
  for(let n=0;n<2*L;n++){
    const t=120+theta(n,L,1)
    receipt.sample(n,hold(a,b,t,agree&&contact(t),blockGrant))
  }
  const grant=receipt.decode().count===L
  return {ticks:6*L,error:PI/(4*L),count:request.count,sign:grant?request.sign:0,
    k:grant?request.k:null,grant,...(distinct?{sentBack,expected:encode(now),received:returned.count}:{})}
}
