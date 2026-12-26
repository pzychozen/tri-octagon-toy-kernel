// A constant scale and two overlapping half-plane tests.
// The first is the finite-gate contact condition. The second is an added,
// rotating comparison of the two local faces using their current powers.
// No width estimate enters the sender, no spring command reaches the decoder.
import {readFileSync} from 'node:fs'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {supports} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {panelMap,readPanels} from '../../../notebook/TriOcta_Lab/web/portal-panel.js'
import {free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {springSignal,link} from '../../NGI_07_20261225/gate/spring.mjs'
const geo=JSON.parse(readFileSync(new URL('../../../notebook/043_Monster_Cube/geometry.json',import.meta.url)))
export const model=frame({vertices:geo.shell,faces:geo.faces})
const panel=panelMap(model),H=Math.PI/2
export const fixedScale=2/(2+4*Math.sqrt(3)*Math.max(...supports(1,15)))
export const contact=theta=>Math.max(...supports(fixedScale,theta))>1e-12
export function select(r,i,theta){
  const a=theta*Math.PI/30
  return r*Math.cos(a)-i*Math.sin(a)>0
}
export function shutter(I,theta){
  if(!contact(theta))return false
  const [p0,p1,p2]=readPanels(I,panel).powers
  const r=p0-(p1+p2)/2,i=Math.sqrt(3)*(p1-p2)/2
  return Math.hypot(r,i)>1e-10 && select(r,i,theta)
}
// Both ends share an indexed angular frame starting at 15°.
// A partial pulse must touch exactly one edge of the contact interval.
export function observer(levels=255,offset=.5){
  let count=0,first=Infinity,last=-1
  return {
    sample(n,e){
      if(Math.abs(e)>1e-10){count++;first=Math.min(n,first);last=n}
    },
    decode(){
      const ticks=2*levels
      const error=H*Math.max(offset,1-offset)/levels
      const ok=count>0&&last-first+1===count&&last<levels&&(first===0||last===levels-1)
      return {ticks,count,error,k:ok?H*count/levels:null,sign:!ok||count===levels?0:first===0?-1:1}
    }
  }
}
// Deterministic local analog reading at each update. No internal state reset.
export function live(inner,outer,{levels=255,route='spring',offset=.5}={}){
  if(!Number.isInteger(levels)||levels<2||!(offset>0&&offset<1))throw Error('Invalid pulse grid')
  const I=inner.pair??inner,O=outer.pair??outer,sink=observer(levels,offset)
  for(let n=0;n<2*levels;n++){
    const {h,v}=O[0]
    link(I[0],O[0],shutter(I,15+30*(n+offset)/levels),route)
    free(I[1],'Z');free(O[1],'Z')
    sink.sample(n,springSignal(h,v,O[0].v,O[0].z))
  }
  return sink.decode()
}
