// Standalone NGI 07 experiment. The gate function is unchanged.
// New actuator law: translate the measured inner half-width k to a temporary
// shell scale for ONE 60-degree uniform sweep. Receiver counts open samples.
import {supports} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
const H=Math.PI/2
const root=4*Math.sqrt(3)
export function frameTicks(bits=8,spacing=1){
  if(!Number.isInteger(bits)||bits<1||bits>16||!Number.isInteger(spacing)||spacing<1||spacing>32)throw RangeError('pulse settings')
  return (2**bits+1)*spacing+1
}
export function encode(k,bits=8,spacing=1){
  const ticks=frameTicks(bits,spacing)
  if(!(Number.isFinite(k)&&k>=0&&k<=H))throw RangeError('half-width in radians')
  const j=Math.round(k/H*(2**bits-1))
  const duty=(j+1)*spacing/ticks
  const boundary=30*(1-duty)
  // Each analytic support equals (s*b_i(theta)-2)/(4 sqrt(3)).
  // Invert its maximum at the desired entry angle.
  return 2/(2+root*Math.max(...supports(1,boundary)))
}
export const isOpen=(s,theta)=>supports(s,theta).some(g=>g>1e-12)
const grids=new Map()
export function countOpen(s,ticks,offset=.23,sense=1){
  // Cache a fixed sweep's actuator-independent geometry. Never store a
  // sample, count, phase, or message after a frame. Bound cache size even
  // for tests with varying offsets.
  const key=[ticks,offset,sense].join('/')
  if(!grids.has(key)){
    if(grids.size>=8)grids.delete(grids.keys().next().value)
    const b=Float64Array.from({length:ticks},(_,n)=>
      2+root*Math.max(...supports(1,sense*60*(n+offset)/ticks)))
    grids.set(key,b)
  }
  const b=grids.get(key)
  let count=0
  for(let n=0;n<ticks;n++)count+=+(s*b[n]-2>root*1e-12)
  return count
}
export function decode(count,bits=8,spacing=1){
  // No scale, message, original labels, face references or sending angle.
  const value=count/spacing-1
  return Number.isInteger(value)&&value>=0&&value<2**bits?H*value/(2**bits-1):null
}
export function transmit(k,bits=8,{spacing=1,offset=.23,slip=0}={}){
  const ticks=frameTicks(bits,spacing)
  const scale=encode(k,bits,spacing)
  const count=countOpen(scale,ticks,offset)+slip
  return {k:decode(count,bits,spacing),ticks,count}
}
